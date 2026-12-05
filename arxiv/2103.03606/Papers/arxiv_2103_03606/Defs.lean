module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kilian Fatras, Thibault Séjourné, Nicolas
   Courty, Rémi Flamary, "Unbalanced minibatch Optimal Transport; applications to Domain
   Adaptation", arXiv:2103.03606 (v1), https://arxiv.org/abs/2103.03606. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Matrix.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Analysis.Convex.Recession.Constant

/-!
# Definitions for Unbalanced Minibatch Optimal Transport (`arXiv:2103.03606v1`)

This module formalizes the core mathematical objects of Fatras, Séjourné, Courty, and Flamary,
*Unbalanced minibatch Optimal Transport; applications to Domain Adaptation* (`arXiv:2103.03606v1`):

1. **Entropy functions, recession constant, and Csiszár divergences** (`related_work.tex:39-47`,
   `appendix.tex:104-110`):
   - `IsEntropyGenerator`: convex, lower-semicontinuous, nonnegative entropy generator
     $\phi : \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$ satisfying $\phi(1) = 0$ (whose continuity
     on $[0, \infty)$ is derived in `IsEntropyGenerator.continuousOn`).
   - `recessionConstant`: `ℝ≥0∞` abbreviation `(TauCeti.recessionConstant φ).toENNReal` wrapping
     canonical `TauCeti.recessionConstant` (`TauCeti.Analysis.Convex.Recession.Constant`), with
     convergence derived from `ConvexOn.tendsto_div_recessionConstant` in
     `IsEntropyGenerator.tendsto_recessionConstant`.
   - Canonical instances `InformationTheory.klFun` ($\phi_{\mathrm{KL}}(t) = t \log t - t + 1$,
     with $\phi'_\infty = \infty$) and `tvGenerator` ($\phi_{\mathrm{TV}}(t) = |t - 1|$, with
     $\phi'_\infty = 1$).
   - `discreteCsiszarDiv` ($D_\phi(p \Vert q)$) and `discreteKLDiv` ($\mathrm{KL}(p \Vert q)$).
2. **Unbalanced Optimal Transport and Unbalanced Sinkhorn Divergence** (`\label{eq-uot-def}`,
   `related_work.tex:44-63`, `appendix.tex:113-119`):
   - `vectorMass`, `planLeftMarginal`, `planRightMarginal`, `planTotalMass`, `NonnegPlan`,
     `BalancedPlanSet`, `uotAdmissiblePlanSet`, `tensorPlan`, `transportPairing`, and `planKLDiv`.
   - `uotEnergy` ($\mathcal{F}(\Pi, C)$), `uotValue` ($\mathrm{OT}_\phi^{\tau, \varepsilon}$),
     `uotOptimalPlanSet` ($\mathrm{Opt}_h$), and `unbalancedSinkhornDiv`
     ($S_\phi^{\tau, \varepsilon}$).
3. **Measure-Theoretic Gaussian–Hellinger UOT Primal Formulation** (`robust.tex:30-35`,
   `appendix.tex:125-138`):
   - `ghPrimalEnergy`, `ghAdmissiblePlans`, and `ghPrimalValue` ($\mathrm{GH}_\tau =
     \mathrm{OT}_{\mathrm{KL}}^{\tau, 0}$). Measure-theoretic balanced Optimal Transport
     $\mathrm{OT}^{\infty, 0}$ is formalized directly on `TauCeti.transportCost` and
     `TauCeti.kantorovichDualValue` in `Robustness.lean`.
4. **Minibatch Optimal Transport Estimators and Lifted Plans**
   (`\label{def:ground_cost}`, `\label{eq:minibatchTPlifted}`, `\label{def:expectationMinibatch}`,
   `\label{def:minibatch_wasserstein}`, `\label{def:AVG_OT_plan}`, `\label{def:discrete}`,
   `\label{def:sub_discrete}`, `minibatch.tex:11-56`, `appendix.tex:28-56`):
   - `groundCostMatrix`, `uniformWeight`, `scaledUniformWeight`, `extractMinibatch`,
     `selectionMatrix` ($Q_I$), `liftMinibatchPlan` ($\Pi_{I, J} = Q_I^\top \Pi^m_{I, J} Q_J$), and
     `MinibatchIndexPair` ($\Gamma = \mathcal{P}_m \times \mathcal{P}_m$).
   - General two-sample minibatch kernel estimators `expectedMinibatchKernel`,
     `completeMinibatchKernel`, and `incompleteMinibatchKernel`, together with their specializations
     to single-matrix costs (`expectedMinibatchOT`, `completeMinibatchOT`, `incompleteMinibatchOT`)
     and to the three-term Unbalanced Sinkhorn Divergence (`minibatchSinkhornKernel`,
     `expectedMinibatchSinkhorn`, `completeMinibatchSinkhorn`, `incompleteMinibatchSinkhorn`).
   - `averagedMinibatchPlan` ($\overline{\Pi}^m$) and `incompleteMinibatchPlan`
     ($\widetilde{\Pi}_k^m$).
5. **Joint Unbalanced Minibatch Optimal Transport (JUMBOT) for Domain Adaptation**
   (`\label{def:jdot}`, `domain_adaptation.tex:60-70`):
   - `jumbotGroundCost` and `jumbotObjective`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2103_03606

/-! ### 1. Entropy Generators, Recession Constant, and Discrete Csiszár Divergences -/

/-- Standing properties of a Csiszár entropy generator $\phi : \mathbb{R} \to \mathbb{R}$
(`related_work.tex:39`, `appendix.tex:104-110`): $\phi$ is convex, lower-semicontinuous, and
nonnegative on $[0, \infty)$ with $\phi(1) = 0$. -/
structure IsEntropyGenerator (φ : ℝ → ℝ) : Prop where
  convexOn : ConvexOn ℝ (Set.Ici 0) φ
  lowerSemicontinuousOn : LowerSemicontinuousOn φ (Set.Ici 0)
  map_one : φ 1 = 0
  nonneg : ∀ t ≥ 0, 0 ≤ φ t

/-- Logical characterization of `IsEntropyGenerator`. -/
theorem isEntropyGenerator_iff {φ : ℝ → ℝ} :
    IsEntropyGenerator φ ↔
      ConvexOn ℝ (Set.Ici 0) φ ∧
      LowerSemicontinuousOn φ (Set.Ici 0) ∧
      φ 1 = 0 ∧
      ∀ t ≥ 0, 0 ≤ φ t :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- At $t = 0$, any entropy generator satisfies $\phi(0) \ge 0$. -/
theorem IsEntropyGenerator.map_zero_nonneg {φ : ℝ → ℝ} (hφ : IsEntropyGenerator φ) :
    0 ≤ φ 0 :=
  hφ.nonneg 0 le_rfl

/-- Every convex, lower-semicontinuous entropy generator on $[0, \infty)$ is continuous on
$[0, \infty)$: interior convexity gives continuity on $(0, \infty)$, while convexity on $[0, 1]$
combines with lower semicontinuity at $0$ to give right-continuity at $0$. -/
theorem IsEntropyGenerator.continuousOn {φ : ℝ → ℝ} (hφ : IsEntropyGenerator φ) :
    ContinuousOn φ (Set.Ici 0) := by
  refine hφ.convexOn.continuousOn_Ici ?_
  rw [continuousWithinAt_iff_lower_upperSemicontinuousWithinAt]
  refine ⟨hφ.lowerSemicontinuousOn 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0), ?_⟩
  rw [upperSemicontinuousWithinAt_iff]
  intro y hy
  have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Ici 0] (0 : ℝ) :=
    Icc_mem_nhdsGE zero_lt_one
  have hlin : Tendsto (fun t : ℝ ↦ (1 - t) * φ 0 + t * φ 1) (𝓝[Set.Ici 0] 0) (𝓝 (φ 0)) := by
    have hcont : Continuous (fun t : ℝ ↦ (1 - t) * φ 0 + t * φ 1) := by fun_prop
    have h0 : (1 - (0 : ℝ)) * φ 0 + (0 : ℝ) * φ 1 = φ 0 := by ring
    have h := (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ici 0))
    rwa [h0] at h
  filter_upwards [hmem, hlin.eventually (gt_mem_nhds hy)] with t ht hlt
  have hconv : φ t ≤ (1 - t) * φ 0 + t * φ 1 := by
    have := hφ.convexOn.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (zero_le_one' ℝ)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    simpa [smul_eq_mul] using this
  exact lt_of_le_of_lt hconv hlt

/-- Nonnegative extended-real recession constant $\phi'_\infty = \lim_{x \to +\infty} \phi(x) / x
\in [0, \infty]$ of an entropy generator $\phi$ (`related_work.tex:39`, `appendix.tex:104`),
defined via `(TauCeti.recessionConstant φ).toENNReal`
(`TauCeti.Analysis.Convex.Recession.Constant`). -/
noncomputable abbrev recessionConstant (φ : ℝ → ℝ) : ℝ≥0∞ :=
  (TauCeti.recessionConstant φ).toENNReal

/-- Definitional unfolding of `recessionConstant` to `(TauCeti.recessionConstant φ).toENNReal`. -/
theorem recessionConstant_def (φ : ℝ → ℝ) :
    recessionConstant φ = (TauCeti.recessionConstant φ).toENNReal := rfl

/-- For any entropy generator $\phi$, `TauCeti.recessionConstant φ` is nonnegative in `EReal`. -/
theorem IsEntropyGenerator.tauCeti_recessionConstant_nonneg {φ : ℝ → ℝ}
    (hφ : IsEntropyGenerator φ) : 0 ≤ TauCeti.recessionConstant φ := by
  refine ge_of_tendsto hφ.convexOn.tendsto_div_recessionConstant ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact EReal.coe_nonneg.mpr (div_nonneg (hφ.nonneg x hx.le) hx.le)

/-- For any entropy generator $\phi$, casting `recessionConstant φ` to `EReal` recovers
`TauCeti.recessionConstant φ`. -/
theorem IsEntropyGenerator.coe_recessionConstant {φ : ℝ → ℝ} (hφ : IsEntropyGenerator φ) :
    (recessionConstant φ : EReal) = TauCeti.recessionConstant φ :=
  EReal.coe_toENNReal hφ.tauCeti_recessionConstant_nonneg

/-- For any entropy generator $\phi$, the difference quotient $\phi(x) / (x - 1)$ is monotone
nondecreasing on $(1, \infty)$. -/
theorem IsEntropyGenerator.monotoneOn_div_sub_one {φ : ℝ → ℝ} (hφ : IsEntropyGenerator φ) :
    MonotoneOn (fun x : ℝ ↦ φ x / (x - 1)) (Set.Ioi 1) := by
  intro x hx y hy hxy
  have hx' : x ∈ Set.Ici (0 : ℝ) \ {1} :=
    ⟨le_of_lt (zero_lt_one.trans hx), ne_of_gt hx⟩
  have hy' : y ∈ Set.Ici (0 : ℝ) \ {1} :=
    ⟨le_of_lt (zero_lt_one.trans hy), ne_of_gt hy⟩
  have hslope := hφ.convexOn.slope_mono (zero_le_one' ℝ) hx' hy' hxy
  simpa [slope_def_field, hφ.map_one] using hslope

/-- For any entropy generator $\phi$, the limit $\lim_{x \to +\infty} \phi(x) / x$ exists in
$[0, \infty]$ and equals `recessionConstant φ`, derived from
`ConvexOn.tendsto_div_recessionConstant`. -/
theorem IsEntropyGenerator.tendsto_recessionConstant {φ : ℝ → ℝ} (hφ : IsEntropyGenerator φ) :
    Tendsto (fun x : ℝ ↦ ENNReal.ofReal (φ x / x)) atTop (𝓝 (recessionConstant φ)) := by
  have h := (EReal.continuous_toENNReal.continuousAt.tendsto).comp
    hφ.convexOn.tendsto_div_recessionConstant
  simpa [Function.comp_def, EReal.toENNReal_coe, recessionConstant_def] using h

/-- When `recessionConstant φ < ∞`, $\phi$ is subadditive with respect to its asymptotic slope:
$\phi(u + v) \le \phi(u) + \phi'_\infty v$ for all $u, v \ge 0$. -/
theorem IsEntropyGenerator.map_add_le_add_recession {φ : ℝ → ℝ} (hφ : IsEntropyGenerator φ)
    (hfin : recessionConstant φ ≠ ∞) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    φ (u + v) ≤ φ u + (recessionConstant φ).toReal * v := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp
  have hlim_real : Tendsto (fun x : ℝ ↦ φ x / x) atTop (𝓝 (recessionConstant φ).toReal) := by
    have hto := (ENNReal.continuousAt_toReal hfin).tendsto.comp hφ.tendsto_recessionConstant
    refine hto.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact ENNReal.toReal_ofReal (div_nonneg (hφ.nonneg x hx.le) hx.le)
  have hsecant : Tendsto (fun x : ℝ ↦ (φ x - φ u) / (x - u)) atTop
      (𝓝 (recessionConstant φ).toReal) := by
    have h1 : Tendsto (fun x : ℝ ↦ x / (x - u)) atTop (𝓝 (1 : ℝ)) := by
      have hinv : Tendsto (fun x : ℝ ↦ (1 - u * x⁻¹)⁻¹) atTop (𝓝 ((1 - u * 0)⁻¹)) := by
        refine Filter.Tendsto.inv₀ ?_ (by norm_num)
        exact tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
      norm_num at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop (u + 1)] with x hx
      have hxu : x - u ≠ 0 := by linarith
      have hx0 : x ≠ 0 := by linarith
      field_simp [hxu, hx0]
    have h2 : Tendsto (fun x : ℝ ↦ φ u / (x - u)) atTop (𝓝 (0 : ℝ)) := by
      have hsub : Tendsto (fun x : ℝ ↦ x - u) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-u) tendsto_id
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsub)
    have hcomb : Tendsto (fun x : ℝ ↦ (φ x / x) * (x / (x - u)) - φ u / (x - u)) atTop
        (𝓝 ((recessionConstant φ).toReal * 1 - 0)) :=
      (hlim_real.mul h1).sub h2
    rw [mul_one, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (u + 1)] with x hx
    have hxu : x - u ≠ 0 := by linarith
    have hx0 : x ≠ 0 := by linarith
    field_simp [hxu, hx0]
  have hbound : (φ (u + v) - φ u) / v ≤ (recessionConstant φ).toReal := by
    refine ge_of_tendsto hsecant ?_
    filter_upwards [eventually_gt_atTop (u + v)] with x hx
    have huv_in : u + v ∈ Set.Ici (0 : ℝ) \ {u} :=
      Set.mem_sdiff_singleton.mpr
        ⟨add_nonneg hu hv_pos.le, ne_of_gt (lt_add_of_pos_right u hv_pos)⟩
    have hx_in : x ∈ Set.Ici (0 : ℝ) \ {u} :=
      Set.mem_sdiff_singleton.mpr ⟨le_trans (add_nonneg hu hv_pos.le) hx.le,
        ne_of_gt (lt_trans (lt_add_of_pos_right u hv_pos) hx)⟩
    have hslope := hφ.convexOn.slope_mono (hu : u ∈ Set.Ici 0) huv_in hx_in hx.le
    simpa [slope_def_field, add_sub_cancel_left] using hslope
  have := (div_le_iff₀ hv_pos).mp hbound
  linarith

/-- Mathlib's `InformationTheory.klFun` ($\phi_{\mathrm{KL}}(t) = t \log t + 1 - t$) is an entropy
generator (`related_work.tex:39`, `appendix.tex:109`). -/
theorem isEntropyGenerator_klFun : IsEntropyGenerator InformationTheory.klFun where
  convexOn := InformationTheory.convexOn_klFun
  lowerSemicontinuousOn :=
    InformationTheory.continuous_klFun.lowerSemicontinuous.lowerSemicontinuousOn _
  map_one := InformationTheory.klFun_one
  nonneg := fun _ ht ↦ InformationTheory.klFun_nonneg ht

/-- The Kullback–Leibler generator `InformationTheory.klFun` has infinite recession constant
$\phi'_\infty = \infty$. -/
theorem recessionConstant_klFun : recessionConstant InformationTheory.klFun = ∞ := by
  have htop : TauCeti.recessionConstant InformationTheory.klFun = ⊤ := by
    refine TauCeti.recessionConstant_eq_of_tendsto ?_
    have hlog : Tendsto (fun x : ℝ ↦ Real.log x - 1 + 1 / x) atTop atTop := by
      have h1 : Tendsto (fun x : ℝ ↦ Real.log x - 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-1) Real.tendsto_log_atTop
      exact h1.atTop_add (tendsto_const_nhds.div_atTop tendsto_id)
    refine (EReal.tendsto_coe_atTop.comp hlog).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply]
    congr 1
    rw [InformationTheory.klFun_apply]
    field_simp [hx.ne']
    ring
  simp [recessionConstant_def, htop]

/-- The Total Variation entropy generator $\phi_{\mathrm{TV}}(t) = |t - 1|$
(`related_work.tex:39`, `appendix.tex:109`). -/
def tvGenerator (t : ℝ) : ℝ :=
  |t - 1|

/-- Definitional unfolding of `tvGenerator`. -/
theorem tvGenerator_def (t : ℝ) : tvGenerator t = |t - 1| := rfl

/-- `tvGenerator 1 = 0`. -/
@[simp, grind =]
theorem tvGenerator_one : tvGenerator 1 = 0 := by
  simp [tvGenerator]

/-- `tvGenerator 0 = 1`. -/
@[simp, grind =]
theorem tvGenerator_zero : tvGenerator 0 = 1 := by
  simp [tvGenerator]

/-- `tvGenerator t ≥ 0` for all $t \in \mathbb{R}$. -/
theorem tvGenerator_nonneg (t : ℝ) : 0 ≤ tvGenerator t :=
  abs_nonneg _

/-- `tvGenerator t = 0` if and only if $t = 1$. -/
theorem tvGenerator_eq_zero_iff {t : ℝ} : tvGenerator t = 0 ↔ t = 1 :=
  abs_eq_zero.trans sub_eq_zero

/-- `tvGenerator` is a valid Csiszár entropy generator (`appendix.tex:109`). -/
theorem isEntropyGenerator_tvGenerator : IsEntropyGenerator tvGenerator where
  convexOn := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [tvGenerator, smul_eq_mul]
    calc
      |a * x + b * y - 1| = |a * (x - 1) + b * (y - 1)| := by
        congr 1
        linarith
      _ ≤ |a * (x - 1)| + |b * (y - 1)| := abs_add_le _ _
      _ = a * |x - 1| + b * |y - 1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  lowerSemicontinuousOn :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).lowerSemicontinuous
      |>.lowerSemicontinuousOn _
  map_one := tvGenerator_one
  nonneg := fun t _ ↦ tvGenerator_nonneg t

/-- The Total Variation generator `tvGenerator` has recession constant $\phi'_\infty = 1$. -/
theorem recessionConstant_tvGenerator : recessionConstant tvGenerator = 1 := by
  refine tendsto_nhds_unique isEntropyGenerator_tvGenerator.tendsto_recessionConstant ?_
  have hreal : Tendsto (fun x : ℝ ↦ (x - 1) / x) atTop (𝓝 (1 : ℝ)) := by
    have hinv : Tendsto (fun x : ℝ ↦ 1 - x⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_inv_atTop_zero
    rw [sub_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  have henn : Tendsto (fun x : ℝ ↦ ENNReal.ofReal ((x - 1) / x)) atTop (𝓝 (1 : ℝ≥0∞)) := by
    have hcomp := (ENNReal.continuous_ofReal.continuousAt (x := 1)).tendsto.comp hreal
    simpa [Function.comp_def] using hcomp
  refine henn.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simp only [tvGenerator, abs_of_pos (sub_pos.mpr hx)]

/-- Discrete Csiszár divergence (`related_work.tex:39`, `appendix.tex:106-108`):
$$D_\phi(p \Vert q) =
  \sum_{i : q_i > 0} \phi(p_i / q_i) q_i + \phi'_\infty \sum_{i : q_i \le 0} p_i,$$
evaluated on finite-energy admissible pairs (where $q_i = 0 \implies p_i = 0$ whenever
$\phi'_\infty = \infty$). -/
noncomputable def discreteCsiszarDiv (φ : ℝ → ℝ) {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) : ℝ :=
  ∑ i : ι, if 0 < q i then φ (p i / q i) * q i else (recessionConstant φ).toReal * p i

/-- Definitional unfolding of `discreteCsiszarDiv`. -/
theorem discreteCsiszarDiv_def (φ : ℝ → ℝ) {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) :
    discreteCsiszarDiv φ p q =
      ∑ i : ι, if 0 < q i then φ (p i / q i) * q i else (recessionConstant φ).toReal * p i := rfl

/-- When $q > 0$, `discreteCsiszarDiv` simplifies to $\sum_i \phi(p_i / q_i) q_i$. -/
theorem discreteCsiszarDiv_of_pos (φ : ℝ → ℝ) {ι : Type*} [Fintype ι]
    (p : ι → ℝ) {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    discreteCsiszarDiv φ p q = ∑ i : ι, φ (p i / q i) * q i :=
  Finset.sum_congr rfl fun i _ ↦ ite_eq_left (hq i)

/-- For any entropy generator $\phi$ and nonnegative vector $p \ge 0$, $D_\phi(p \Vert q) \ge 0$. -/
theorem IsEntropyGenerator.discreteCsiszarDiv_nonneg {φ : ℝ → ℝ}
    (hφ : IsEntropyGenerator φ) {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    0 ≤ discreteCsiszarDiv φ p q := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases hqi : 0 < q i
  · rw [ite_eq_left hqi]
    exact mul_nonneg (hφ.nonneg _ (div_nonneg (hp i) hqi.le)) hqi.le
  · rw [ite_eq_right hqi]
    exact mul_nonneg ENNReal.toReal_nonneg (hp i)

/-- For any entropy generator $\phi$ and nonnegative vector $q \ge 0$, $D_\phi(q \Vert q) = 0$. -/
theorem IsEntropyGenerator.discreteCsiszarDiv_self {φ : ℝ → ℝ}
    (hφ : IsEntropyGenerator φ) {ι : Type*} [Fintype ι] {q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) :
    discreteCsiszarDiv φ q q = 0 := by
  rw [discreteCsiszarDiv_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hq i) with hq0 | hqi
  · rw [← hq0, ite_eq_right (lt_irrefl 0), mul_zero]
  · rw [ite_eq_left hqi, div_self hqi.ne', hφ.map_one, zero_mul]

/-- Discrete Kullback–Leibler divergence defined via `InformationTheory.klFun`
(`related_work.tex:39`). -/
noncomputable def discreteKLDiv {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i : ι, InformationTheory.klFun (p i / q i) * q i

/-- Definitional unfolding of `discreteKLDiv`. -/
theorem discreteKLDiv_def {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    discreteKLDiv p q = ∑ i : ι, InformationTheory.klFun (p i / q i) * q i := rfl

/-- Nonnegativity of `discreteKLDiv` for nonnegative vectors $p, q \ge 0$. -/
theorem discreteKLDiv_nonneg {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    0 ≤ discreteKLDiv p q :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (InformationTheory.klFun_nonneg (div_nonneg (hp i) (hq i))) (hq i)

/-- Self-divergence $\mathrm{KL}(q \Vert q) = 0$ for nonnegative weights $q \ge 0$. -/
theorem discreteKLDiv_self {ι : Type*} [Fintype ι] {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) :
    discreteKLDiv q q = 0 := by
  rw [discreteKLDiv_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hq i) with hq0 | hqi
  · rw [← hq0, mul_zero]
  · rw [div_self hqi.ne', InformationTheory.klFun_one, zero_mul]

/-- For nonnegative $q \ge 0$, `discreteCsiszarDiv InformationTheory.klFun p q` agrees with
`discreteKLDiv p q`. -/
theorem discreteCsiszarDiv_klFun_eq_discreteKLDiv {ι : Type*} [Fintype ι] (p : ι → ℝ)
    {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) :
    discreteCsiszarDiv InformationTheory.klFun p q = discreteKLDiv p q := by
  rw [discreteCsiszarDiv_def, discreteKLDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hq i) with hq0 | hqi
  · rw [← hq0, ite_eq_right (lt_irrefl 0), recessionConstant_klFun, ENNReal.toReal_top, zero_mul,
      mul_zero]
  · exact ite_eq_left hqi

/-! ### 2. Transport Plans, Marginals, UOT Energy, and Unbalanced Sinkhorn Divergence -/

/-- Total mass $m(\aa) = \sum_i a_i$ of a discrete weight vector $\aa : \iota \to \mathbb{R}$. -/
def vectorMass {ι : Type*} [Fintype ι] (a : ι → ℝ) : ℝ :=
  ∑ i : ι, a i

/-- Definitional unfolding of `vectorMass`. -/
theorem vectorMass_def {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    vectorMass a = ∑ i : ι, a i := rfl

/-- Nonnegativity of `vectorMass` for nonnegative weights $\aa \ge 0$. -/
theorem vectorMass_nonneg {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    0 ≤ vectorMass a :=
  Finset.sum_nonneg fun i _ ↦ ha i

/-- Left (row) marginal $(\Pi_1)_i = (\Pi \mathbf{1})_i = \sum_j \Pi_{i, j}$ of a transport plan
$P$ (`appendix.tex:117`). -/
def planLeftMarginal {ι κ : Type*} [Fintype κ] (P : Matrix ι κ ℝ) (i : ι) : ℝ :=
  ∑ j : κ, P i j

/-- Definitional unfolding of `planLeftMarginal`. -/
theorem planLeftMarginal_def {ι κ : Type*} [Fintype κ] (P : Matrix ι κ ℝ) :
    planLeftMarginal P = fun i ↦ ∑ j : κ, P i j := rfl

/-- Pointwise evaluation of `planLeftMarginal`. -/
@[simp, grind =]
theorem planLeftMarginal_apply {ι κ : Type*} [Fintype κ] (P : Matrix ι κ ℝ) (i : ι) :
    planLeftMarginal P i = ∑ j : κ, P i j := rfl

/-- Right (column) marginal $(\Pi_2)_j = (\Pi^\top \mathbf{1})_j = \sum_i \Pi_{i, j}$ of a
transport plan $P$ (`appendix.tex:117`). -/
def planRightMarginal {ι κ : Type*} [Fintype ι] (P : Matrix ι κ ℝ) (j : κ) : ℝ :=
  ∑ i : ι, P i j

/-- Definitional unfolding of `planRightMarginal`. -/
theorem planRightMarginal_def {ι κ : Type*} [Fintype ι] (P : Matrix ι κ ℝ) :
    planRightMarginal P = fun j ↦ ∑ i : ι, P i j := rfl

/-- Pointwise evaluation of `planRightMarginal`. -/
@[simp, grind =]
theorem planRightMarginal_apply {ι κ : Type*} [Fintype ι] (P : Matrix ι κ ℝ) (j : κ) :
    planRightMarginal P j = ∑ i : ι, P i j := rfl

/-- Left marginal of $P^\top$ is `planRightMarginal P`. -/
@[simp, grind =]
theorem planLeftMarginal_transpose {ι κ : Type*} [Fintype ι] (P : Matrix ι κ ℝ) :
    planLeftMarginal P.transpose = planRightMarginal P := rfl

/-- Right marginal of $P^\top$ is `planLeftMarginal P`. -/
@[simp, grind =]
theorem planRightMarginal_transpose {ι κ : Type*} [Fintype κ] (P : Matrix ι κ ℝ) :
    planRightMarginal P.transpose = planLeftMarginal P := rfl

/-- Total mass $\|\Pi\|_1 = \sum_{i, j} \Pi_{i, j}$ of a transport plan $P$
(`appendix.tex:227`). -/
def planTotalMass {ι κ : Type*} [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, P i j

/-- Definitional unfolding of `planTotalMass`. -/
theorem planTotalMass_def {ι κ : Type*} [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ) :
    planTotalMass P = ∑ i : ι, ∑ j : κ, P i j := rfl

/-- The total mass of $P$ equals the mass of its left marginal. -/
theorem vectorMass_planLeftMarginal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι κ ℝ) :
    vectorMass (planLeftMarginal P) = planTotalMass P := rfl

/-- The mass of the right marginal equals `planTotalMass`. -/
theorem vectorMass_planRightMarginal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι κ ℝ) :
    vectorMass (planRightMarginal P) = planTotalMass P :=
  Finset.sum_comm

/-- Nonnegativity predicate $P \in \mathbb{R}_{\ge 0}^{\iota \times \kappa}$ for a discrete
transport plan. -/
def NonnegPlan {ι κ : Type*} (P : Matrix ι κ ℝ) : Prop :=
  ∀ i j, 0 ≤ P i j

/-- Definitional unfolding of `NonnegPlan`. -/
theorem nonnegPlan_def {ι κ : Type*} (P : Matrix ι κ ℝ) :
    NonnegPlan P ↔ ∀ i j, 0 ≤ P i j := Iff.rfl

/-- Logical characterization of `NonnegPlan`. -/
@[simp, grind =]
theorem nonnegPlan_iff {ι κ : Type*} {P : Matrix ι κ ℝ} :
    NonnegPlan P ↔ ∀ i j, 0 ≤ P i j := Iff.rfl

/-- The zero matrix is a nonnegative plan. -/
theorem nonnegPlan_zero {ι κ : Type*} : NonnegPlan (0 : Matrix ι κ ℝ) :=
  fun _ _ ↦ le_rfl

/-- If $P$ is a nonnegative plan, its left marginal is nonnegative. -/
theorem NonnegPlan.planLeftMarginal_nonneg {ι κ : Type*} [Fintype κ] {P : Matrix ι κ ℝ}
    (hP : NonnegPlan P) (i : ι) : 0 ≤ planLeftMarginal P i :=
  Finset.sum_nonneg fun j _ ↦ hP i j

/-- If $P$ is a nonnegative plan, its right marginal is nonnegative. -/
theorem NonnegPlan.planRightMarginal_nonneg {ι κ : Type*} [Fintype ι] {P : Matrix ι κ ℝ}
    (hP : NonnegPlan P) (j : κ) : 0 ≤ planRightMarginal P j :=
  Finset.sum_nonneg fun i _ ↦ hP i j

/-- If $P$ is a nonnegative plan, its total mass is nonnegative. -/
theorem NonnegPlan.planTotalMass_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Matrix ι κ ℝ} (hP : NonnegPlan P) : 0 ≤ planTotalMass P :=
  Finset.sum_nonneg fun i _ ↦ hP.planLeftMarginal_nonneg i

/-- The balanced transport polytope
$U(\aa, \bb) = \{P \in \mathbb{R}_{\ge 0}^{\iota \times \kappa} \mid P \mathbf{1} = \aa \land
P^\top \mathbf{1} = \bb\}$. -/
def BalancedPlanSet {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) :
    Set (Matrix ι κ ℝ) :=
  {P | NonnegPlan P ∧ planLeftMarginal P = a ∧ planRightMarginal P = b}

/-- Definitional unfolding of `BalancedPlanSet`. -/
theorem balancedPlanSet_def {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) :
    BalancedPlanSet a b =
      {P | NonnegPlan P ∧ planLeftMarginal P = a ∧ planRightMarginal P = b} := rfl

/-- Membership characterization for `BalancedPlanSet`. -/
@[simp, grind =]
theorem mem_balancedPlanSet_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ} :
    P ∈ BalancedPlanSet a b ↔
      NonnegPlan P ∧ planLeftMarginal P = a ∧ planRightMarginal P = b := Iff.rfl

/-- Product measure / tensor-product transport plan $(\aa \otimes \bb)_{i, j} = a_i b_j$
(`appendix.tex:116`). -/
def tensorPlan {ι κ : Type*} (a : ι → ℝ) (b : κ → ℝ) : Matrix ι κ ℝ :=
  fun i j ↦ a i * b j

/-- Definitional unfolding of `tensorPlan`. -/
theorem tensorPlan_def {ι κ : Type*} (a : ι → ℝ) (b : κ → ℝ) :
    tensorPlan a b = fun i j ↦ a i * b j := rfl

/-- Entrywise evaluation of `tensorPlan`. -/
@[simp, grind =]
theorem tensorPlan_apply {ι κ : Type*} (a : ι → ℝ) (b : κ → ℝ) (i : ι) (j : κ) :
    tensorPlan a b i j = a i * b j := rfl

/-- For nonnegative weights $\aa, \bb \ge 0$, `tensorPlan a b` is a nonnegative plan. -/
theorem nonnegPlan_tensorPlan {ι κ : Type*} {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    NonnegPlan (tensorPlan a b) :=
  fun i j ↦ mul_nonneg (ha i) (hb j)

/-- Left marginal of `tensorPlan a b` is $m(\bb) \cdot \aa$. -/
theorem planLeftMarginal_tensorPlan {ι κ : Type*} [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) (i : ι) :
    planLeftMarginal (tensorPlan a b) i = a i * vectorMass b := by
  simp only [planLeftMarginal_apply, tensorPlan_apply, vectorMass_def, ← Finset.mul_sum]

/-- Right marginal of `tensorPlan a b` is $m(\aa) \cdot \bb$. -/
theorem planRightMarginal_tensorPlan {ι κ : Type*} [Fintype ι] (a : ι → ℝ) (b : κ → ℝ) (j : κ) :
    planRightMarginal (tensorPlan a b) j = vectorMass a * b j := by
  simp only [planRightMarginal_apply, tensorPlan_apply, vectorMass_def, ← Finset.sum_mul]

/-- Total mass of `tensorPlan a b` is $m(\aa) m(\bb)$. -/
@[simp, grind =]
theorem planTotalMass_tensorPlan {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) :
    planTotalMass (tensorPlan a b) = vectorMass a * vectorMass b := by
  rw [← vectorMass_planLeftMarginal, vectorMass_def]
  simp_rw [planLeftMarginal_tensorPlan]
  rw [← Finset.sum_mul, ← vectorMass_def]

/-- Admissible finite-energy cone for discrete UOT (`\label{eq-uot-def}`, `related_work.tex:47`,
`appendix.tex:116`): nonnegative plans $P \ge 0$ satisfying $P \ll \aa \otimes \bb$
($a_i b_j = 0 \implies P_{i, j} = 0$) whenever either $\varepsilon \ne 0$ (so that
$\varepsilon \mathrm{KL}(P \Vert \aa \otimes \bb) < \infty$) or $\tau \ne 0$ and
$\phi'_\infty = \infty$ (so that $\tau D_\phi(P_1 \Vert \aa) + \tau D_\phi(P_2 \Vert \bb) <
\infty$, since $P_1 \ll \aa \land P_2 \ll \bb \iff P \ll \aa \otimes \bb$ for $P \ge 0$). For
strictly positive weights $\aa, \bb > 0$ (or when $\varepsilon = 0$ and $\phi'_\infty < \infty$),
this equals `{P | NonnegPlan P}`. -/
def uotAdmissiblePlanSet (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*} (a : ι → ℝ) (b : κ → ℝ) :
    Set (Matrix ι κ ℝ) :=
  {P | NonnegPlan P ∧
    ((ε ≠ 0 ∨ (τ ≠ 0 ∧ recessionConstant φ = ∞)) → ∀ i j, a i * b j = 0 → P i j = 0)}

/-- Definitional unfolding of `uotAdmissiblePlanSet`. -/
theorem uotAdmissiblePlanSet_def (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*} (a : ι → ℝ) (b : κ → ℝ) :
    uotAdmissiblePlanSet φ τ ε a b =
      {P | NonnegPlan P ∧
        ((ε ≠ 0 ∨ (τ ≠ 0 ∧ recessionConstant φ = ∞)) → ∀ i j, a i * b j = 0 → P i j = 0)} := rfl

/-- Membership characterization for `uotAdmissiblePlanSet`. -/
@[simp, grind =]
theorem mem_uotAdmissiblePlanSet_iff {φ : ℝ → ℝ} {τ ε : ℝ} {ι κ : Type*}
    {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ} :
    P ∈ uotAdmissiblePlanSet φ τ ε a b ↔
      NonnegPlan P ∧
        ((ε ≠ 0 ∨ (τ ≠ 0 ∧ recessionConstant φ = ∞)) → ∀ i j, a i * b j = 0 → P i j = 0) :=
  Iff.rfl

/-- For strictly positive weights $\aa, \bb > 0$, `uotAdmissiblePlanSet φ τ ε a b` is
`{P | NonnegPlan P}` for every $\phi, \tau, \varepsilon$. -/
theorem uotAdmissiblePlanSet_of_pos (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*}
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    uotAdmissiblePlanSet φ τ ε a b = {P | NonnegPlan P} := by
  ext P
  simp only [mem_uotAdmissiblePlanSet_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro _ _ i j hab
  exact absurd hab (mul_pos (ha i) (hb j)).ne'

/-- When $\varepsilon = 0$ and $\phi'_\infty < \infty$, `uotAdmissiblePlanSet φ τ 0 a b` is
`{P | NonnegPlan P}`. -/
theorem uotAdmissiblePlanSet_zero_eps_of_ne_top {φ : ℝ → ℝ} (hfin : recessionConstant φ ≠ ∞)
    (τ : ℝ) {ι κ : Type*} (a : ι → ℝ) (b : κ → ℝ) :
    uotAdmissiblePlanSet φ τ 0 a b = {P | NonnegPlan P} := by
  ext P
  simp [uotAdmissiblePlanSet, hfin]

/-- The zero plan belongs to `uotAdmissiblePlanSet φ τ ε a b`. -/
theorem zero_mem_uotAdmissiblePlanSet (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*}
    (a : ι → ℝ) (b : κ → ℝ) :
    (0 : Matrix ι κ ℝ) ∈ uotAdmissiblePlanSet φ τ ε a b :=
  ⟨nonnegPlan_zero, fun _ _ _ _ ↦ rfl⟩

/-- For nonnegative weights $\aa, \bb \ge 0$, `tensorPlan a b` belongs to
`uotAdmissiblePlanSet φ τ ε a b`. -/
theorem tensorPlan_mem_uotAdmissiblePlanSet (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*}
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    tensorPlan a b ∈ uotAdmissiblePlanSet φ τ ε a b :=
  ⟨nonnegPlan_tensorPlan ha hb, fun _ _ _ hab ↦ hab⟩

/-- Transpose invariance of `uotAdmissiblePlanSet`. -/
theorem transpose_mem_uotAdmissiblePlanSet_iff {φ : ℝ → ℝ} {τ ε : ℝ} {ι κ : Type*}
    {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ} :
    P.transpose ∈ uotAdmissiblePlanSet φ τ ε b a ↔ P ∈ uotAdmissiblePlanSet φ τ ε a b := by
  simp only [mem_uotAdmissiblePlanSet_iff, nonnegPlan_iff, Matrix.transpose_apply]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ h1 j i, fun hcond i j hab ↦ h2 hcond j i (by rwa [mul_comm])⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun j i ↦ h1 i j, fun hcond j i hba ↦ h2 hcond i j (by rwa [mul_comm])⟩⟩

/-- Frobenius / transport pairing $\langle P, C \rangle = \sum_{i, j} P_{i, j} C_{i, j}$
(`appendix.tex:116`). -/
def transportPairing {ι κ : Type*} [Fintype ι] [Fintype κ] (P C : Matrix ι κ ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, P i j * C i j

/-- Definitional unfolding of `transportPairing`. -/
theorem transportPairing_def {ι κ : Type*} [Fintype ι] [Fintype κ] (P C : Matrix ι κ ℝ) :
    transportPairing P C = ∑ i : ι, ∑ j : κ, P i j * C i j := rfl

/-- `transportPairing 0 C = 0`. -/
@[simp, grind =]
theorem transportPairing_zero_left {ι κ : Type*} [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) :
    transportPairing 0 C = 0 := by
  simp [transportPairing_def]

/-- `transportPairing P 0 = 0`. -/
@[simp, grind =]
theorem transportPairing_zero_right {ι κ : Type*} [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ) :
    transportPairing P 0 = 0 := by
  simp [transportPairing_def]

/-- Transpose symmetry of `transportPairing`. -/
theorem transportPairing_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P C : Matrix ι κ ℝ) :
    transportPairing P.transpose C.transpose = transportPairing P C :=
  Finset.sum_comm

/-- Kullback–Leibler divergence $\mathrm{KL}(P \Vert \aa \otimes \bb)$ of an admissible transport
plan $P \ll \aa \otimes \bb$ with respect to $\aa \otimes \bb$, defined via
`InformationTheory.klFun` (`appendix.tex:116`). -/
noncomputable def planKLDiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (P : Matrix ι κ ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, InformationTheory.klFun (P i j / (a i * b j)) * (a i * b j)

/-- Definitional unfolding of `planKLDiv`. -/
theorem planKLDiv_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (P : Matrix ι κ ℝ) :
    planKLDiv a b P =
      ∑ i : ι, ∑ j : κ, InformationTheory.klFun (P i j / (a i * b j)) * (a i * b j) := rfl

/-- Nonnegativity of `planKLDiv` when $\aa, \bb \ge 0$ and $P \ge 0$. -/
theorem planKLDiv_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {P : Matrix ι κ ℝ} (hP : NonnegPlan P) :
    0 ≤ planKLDiv a b P :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg
      (InformationTheory.klFun_nonneg (div_nonneg (hP i j) (mul_nonneg (ha i) (hb j))))
      (mul_nonneg (ha i) (hb j))

/-- At the zero plan $P = 0$, $\mathrm{KL}(0 \Vert \aa \otimes \bb) = m(\aa) m(\bb)$. -/
@[simp, grind =]
theorem planKLDiv_zero {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) :
    planKLDiv a b 0 = vectorMass a * vectorMass b := by
  rw [planKLDiv_def]
  simp only [Matrix.zero_apply, zero_div, InformationTheory.klFun_zero, one_mul]
  exact planTotalMass_tensorPlan a b

/-- At $P = \aa \otimes \bb$ with $\aa, \bb \ge 0$,
$\mathrm{KL}(\aa \otimes \bb \Vert \aa \otimes \bb) = 0$. -/
theorem planKLDiv_tensorPlan {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    planKLDiv a b (tensorPlan a b) = 0 := by
  rw [planKLDiv_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rcases eq_or_lt_of_le (mul_nonneg (ha i) (hb j)) with hab0 | hab
  · rw [← hab0, mul_zero]
  · rw [tensorPlan_apply, div_self hab.ne', InformationTheory.klFun_one, zero_mul]

/-- Transpose symmetry of `planKLDiv`. -/
theorem planKLDiv_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (P : Matrix ι κ ℝ) :
    planKLDiv b a P.transpose = planKLDiv a b P := by
  rw [planKLDiv_def, planKLDiv_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_apply, mul_comm (b j) (a i)]

/-- The discrete Unbalanced Optimal Transport objective functional
$\mathcal{F}(P, C) = \langle P, C \rangle + \tau D_\phi(P_1 \Vert \aa) +
\tau D_\phi(P_2 \Vert \bb) + \varepsilon \mathrm{KL}(P \Vert \aa \otimes \bb)$
(`\label{eq-uot-def}`, `appendix.tex:116-119`). -/
noncomputable def uotEnergy (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (C P : Matrix ι κ ℝ) : ℝ :=
  transportPairing P C +
    τ * discreteCsiszarDiv φ (planLeftMarginal P) a +
    τ * discreteCsiszarDiv φ (planRightMarginal P) b +
    ε * planKLDiv a b P

/-- Definitional unfolding of `uotEnergy`. -/
theorem uotEnergy_def (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (C P : Matrix ι κ ℝ) :
    uotEnergy φ τ ε a b C P =
      transportPairing P C +
        τ * discreteCsiszarDiv φ (planLeftMarginal P) a +
        τ * discreteCsiszarDiv φ (planRightMarginal P) b +
        ε * planKLDiv a b P := rfl

/-- The discrete Unbalanced Optimal Transport value
$\mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb, C) =
\inf_{P \in \mathrm{uotAdmissiblePlanSet}\;\phi\;\tau\;\varepsilon\;\aa\;\bb} \mathcal{F}(P, C)$
(`\label{eq-uot-def}`, `related_work.tex:47-56`, `appendix.tex:116-119`). -/
noncomputable def uotValue (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) : ℝ :=
  sInf (uotEnergy φ τ ε a b C '' uotAdmissiblePlanSet φ τ ε a b)

/-- Definitional unfolding of `uotValue`. -/
theorem uotValue_def (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) :
    uotValue φ τ ε a b C =
      sInf (uotEnergy φ τ ε a b C '' uotAdmissiblePlanSet φ τ ε a b) := rfl

/-- Set of optimal UOT transport plans $\mathrm{Opt}_h(\aa, \bb, C)$ minimizing `uotEnergy` over
`uotAdmissiblePlanSet φ τ ε a b` (`appendix.tex:29, 273`). -/
def uotOptimalPlanSet (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) : Set (Matrix ι κ ℝ) :=
  {P | P ∈ uotAdmissiblePlanSet φ τ ε a b ∧
    IsMinOn (uotEnergy φ τ ε a b C) (uotAdmissiblePlanSet φ τ ε a b) P}

/-- Definitional unfolding of `uotOptimalPlanSet`. -/
theorem uotOptimalPlanSet_def (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) :
    uotOptimalPlanSet φ τ ε a b C =
      {P | P ∈ uotAdmissiblePlanSet φ τ ε a b ∧
        IsMinOn (uotEnergy φ τ ε a b C) (uotAdmissiblePlanSet φ τ ε a b) P} := rfl

/-- Membership characterization for `uotOptimalPlanSet`. -/
@[simp, grind =]
theorem mem_uotOptimalPlanSet_iff {φ : ℝ → ℝ} {τ ε : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} {C P : Matrix ι κ ℝ} :
    P ∈ uotOptimalPlanSet φ τ ε a b C ↔
      P ∈ uotAdmissiblePlanSet φ τ ε a b ∧
        IsMinOn (uotEnergy φ τ ε a b C) (uotAdmissiblePlanSet φ τ ε a b) P := Iff.rfl

/-- The Unbalanced Sinkhorn Divergence $S_\phi^{\tau, \varepsilon}$ (`related_work.tex:60-63`,
`appendix.tex:205-208`):
$$S_\phi^{\tau, \varepsilon}(\aa, \bb, C_{XY}, C_{XX}, C_{YY}) =
  \mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb, C_{XY})
  - \frac{1}{2} \mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \aa, C_{XX})
  - \frac{1}{2} \mathrm{OT}_\phi^{\tau, \varepsilon}(\bb, \bb, C_{YY})
  + \frac{\varepsilon}{2} (m(\aa) - m(\bb))^2.$$ -/
noncomputable def unbalancedSinkhornDiv (φ : ℝ → ℝ) (τ ε : ℝ)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ)
    (C_XY : Matrix ι κ ℝ) (C_XX : Matrix ι ι ℝ) (C_YY : Matrix κ κ ℝ) : ℝ :=
  uotValue φ τ ε a b C_XY -
    (1 / 2 : ℝ) * uotValue φ τ ε a a C_XX -
    (1 / 2 : ℝ) * uotValue φ τ ε b b C_YY +
    (ε / 2) * (vectorMass a - vectorMass b) ^ 2

/-- Definitional unfolding of `unbalancedSinkhornDiv`. -/
theorem unbalancedSinkhornDiv_def (φ : ℝ → ℝ) (τ ε : ℝ)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ)
    (C_XY : Matrix ι κ ℝ) (C_XX : Matrix ι ι ℝ) (C_YY : Matrix κ κ ℝ) :
    unbalancedSinkhornDiv φ τ ε a b C_XY C_XX C_YY =
      uotValue φ τ ε a b C_XY -
        (1 / 2 : ℝ) * uotValue φ τ ε a a C_XX -
        (1 / 2 : ℝ) * uotValue φ τ ε b b C_YY +
        (ε / 2) * (vectorMass a - vectorMass b) ^ 2 := rfl

/-- Nonnegativity of the UOT energy $\mathcal{F}(P, C)$ for any nonnegative transport plan $P \ge 0$
when $C \ge 0$, $\aa, \bb \ge 0$, $\tau, \varepsilon \ge 0$, and $\phi$ is an entropy generator
(`appendix.tex:66-69`). -/
theorem IsEntropyGenerator.uotEnergy_nonneg {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C P : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j) (hP : NonnegPlan P) :
    0 ≤ uotEnergy φ τ ε a b C P := by
  have hpair : 0 ≤ transportPairing P C :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP i j) (hC i j)
  have hleft : 0 ≤ τ * discreteCsiszarDiv φ (planLeftMarginal P) a :=
    mul_nonneg hτ (hφ.discreteCsiszarDiv_nonneg hP.planLeftMarginal_nonneg)
  have hright : 0 ≤ τ * discreteCsiszarDiv φ (planRightMarginal P) b :=
    mul_nonneg hτ (hφ.discreteCsiszarDiv_nonneg hP.planRightMarginal_nonneg)
  have hkl : 0 ≤ ε * planKLDiv a b P :=
    mul_nonneg hε (planKLDiv_nonneg ha hb hP)
  unfold uotEnergy
  linarith

/-- Nonnegativity of $\mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb, C) \ge 0$ under nonnegative
cost $C \ge 0$, weights $\aa, \bb \ge 0$, and $\tau, \varepsilon \ge 0$ (`appendix.tex:66-69`). -/
theorem IsEntropyGenerator.uotValue_nonneg {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j) :
    0 ≤ uotValue φ τ ε a b C := by
  unfold uotValue
  refine Real.sInf_nonneg ?_
  rintro _ ⟨P, hP, rfl⟩
  exact hφ.uotEnergy_nonneg hτ hε ha hb hC hP.1

/-- Transpose symmetry of `uotEnergy`. -/
theorem uotEnergy_transpose (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (C P : Matrix ι κ ℝ) :
    uotEnergy φ τ ε b a C.transpose P.transpose = uotEnergy φ τ ε a b C P := by
  simp only [uotEnergy_def, transportPairing_transpose, planLeftMarginal_transpose,
    planRightMarginal_transpose, planKLDiv_transpose]
  ring

/-- Transpose symmetry of `uotValue`:
$\mathrm{OT}_\phi^{\tau, \varepsilon}(\bb, \aa, C^\top) =
\mathrm{OT}_\phi^{\tau, \varepsilon}(\aa, \bb, C)$ (`appendix.tex:65-70`). -/
theorem uotValue_transpose_symm (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) :
    uotValue φ τ ε b a C.transpose = uotValue φ τ ε a b C := by
  unfold uotValue
  congr 1
  ext val
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨Q.transpose, transpose_mem_uotAdmissiblePlanSet_iff.mp (by simpa using hQ), ?_⟩
    simpa using uotEnergy_transpose φ τ ε b a C.transpose Q
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P.transpose, transpose_mem_uotAdmissiblePlanSet_iff.mpr hP,
      uotEnergy_transpose φ τ ε a b C P⟩

/-- Symmetry of `unbalancedSinkhornDiv` under swapping $(\aa, C_{XX})$ and $(\bb, C_{YY})$ and
transposing $C_{XY}$ (`related_work.tex:65`). -/
theorem unbalancedSinkhornDiv_symm (φ : ℝ → ℝ) (τ ε : ℝ) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ)
    (C_XY : Matrix ι κ ℝ) (C_XX : Matrix ι ι ℝ) (C_YY : Matrix κ κ ℝ) :
    unbalancedSinkhornDiv φ τ ε b a C_XY.transpose C_YY C_XX =
      unbalancedSinkhornDiv φ τ ε a b C_XY C_XX C_YY := by
  simp only [unbalancedSinkhornDiv_def, uotValue_transpose_symm]
  ring

/-! ### 3. Measure-Theoretic Primal Formulation for $\mathrm{GH}_\tau =
  \mathrm{OT}_{\mathrm{KL}}^{\tau, 0}$ -/

/-- Measure-theoretic primal Gaussian–Hellinger / unregularized KL-UOT energy (`appendix.tex:128`):
$$\mathcal{E}_{\mathrm{GH}}^\tau(\mu, \nu, C; \pi) =
  \int C(x, y) \, d\pi(x, y) + \tau \mathrm{KL}(\pi_1 \Vert \mu) +
  \tau \mathrm{KL}(\pi_2 \Vert \nu).$$ -/
noncomputable def ghPrimalEnergy {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (τ : ℝ) (C : α → β → ℝ) (μ : Measure α) (ν : Measure β) (γ : Measure (α × β)) : ℝ :=
  (∫ p, C p.1 p.2 ∂γ) +
    τ * (InformationTheory.klDiv (γ.map Prod.fst) μ).toReal +
    τ * (InformationTheory.klDiv (γ.map Prod.snd) ν).toReal

/-- Definitional unfolding of `ghPrimalEnergy`. -/
theorem ghPrimalEnergy_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (τ : ℝ) (C : α → β → ℝ) (μ : Measure α) (ν : Measure β) (γ : Measure (α × β)) :
    ghPrimalEnergy τ C μ ν γ =
      (∫ p, C p.1 p.2 ∂γ) +
        τ * (InformationTheory.klDiv (γ.map Prod.fst) μ).toReal +
        τ * (InformationTheory.klDiv (γ.map Prod.snd) ν).toReal := rfl

/-- Set of finite positive plans $\pi \in \mathcal{M}_+(\alpha \times \beta)$ with finite cost
integral and finite marginal KL divergences with respect to $\mu$ and $\nu$
(`appendix.tex:128`). -/
def ghAdmissiblePlans {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (C : α → β → ℝ) (μ : Measure α) (ν : Measure β) : Set (Measure (α × β)) :=
  {γ | IsFiniteMeasure γ ∧ Integrable (fun p : α × β ↦ C p.1 p.2) γ ∧
    InformationTheory.klDiv (γ.map Prod.fst) μ ≠ ∞ ∧
    InformationTheory.klDiv (γ.map Prod.snd) ν ≠ ∞}

/-- Definitional unfolding of `ghAdmissiblePlans`. -/
theorem ghAdmissiblePlans_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (C : α → β → ℝ) (μ : Measure α) (ν : Measure β) :
    ghAdmissiblePlans C μ ν =
      {γ | IsFiniteMeasure γ ∧ Integrable (fun p : α × β ↦ C p.1 p.2) γ ∧
        InformationTheory.klDiv (γ.map Prod.fst) μ ≠ ∞ ∧
        InformationTheory.klDiv (γ.map Prod.snd) ν ≠ ∞} := rfl

/-- Membership characterization for `ghAdmissiblePlans`. -/
@[simp, grind =]
theorem mem_ghAdmissiblePlans_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {C : α → β → ℝ} {μ : Measure α} {ν : Measure β} {γ : Measure (α × β)} :
    γ ∈ ghAdmissiblePlans C μ ν ↔
      IsFiniteMeasure γ ∧ Integrable (fun p : α × β ↦ C p.1 p.2) γ ∧
        InformationTheory.klDiv (γ.map Prod.fst) μ ≠ ∞ ∧
        InformationTheory.klDiv (γ.map Prod.snd) ν ≠ ∞ := Iff.rfl

/-- Measure-theoretic primal Gaussian–Hellinger UOT value
$\mathrm{GH}_\tau(\mu, \nu) = \mathrm{OT}_{\mathrm{KL}}^{\tau, 0}(\mu, \nu, C) =
\inf_{\pi \ge 0} \mathcal{E}_{\mathrm{GH}}^\tau(\mu, \nu, C; \pi)$
(`robust.tex:31-35`, `appendix.tex:128-138`). -/
noncomputable def ghPrimalValue {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (τ : ℝ) (C : α → β → ℝ) (μ : Measure α) (ν : Measure β) : ℝ :=
  sInf (ghPrimalEnergy τ C μ ν '' ghAdmissiblePlans C μ ν)

/-- Definitional unfolding of `ghPrimalValue`. -/
theorem ghPrimalValue_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (τ : ℝ) (C : α → β → ℝ) (μ : Measure α) (ν : Measure β) :
    ghPrimalValue τ C μ ν = sInf (ghPrimalEnergy τ C μ ν '' ghAdmissiblePlans C μ ν) := rfl

/-! ### 4. Ground Cost Matrix, Minibatch Extraction, Lifting, and U-Statistic Estimators -/

/-- Ground cost matrix $C(X, Y)_{i, j} = c(x_i, y_j)$ associated with ground cost
$c : \alpha \to \beta \to \mathbb{R}$ and samples $X : \iota \to \alpha$, $Y : \kappa \to \beta$
(`\label{def:ground_cost}`, `intro.tex:102`). -/
def groundCostMatrix {ι κ α β : Type*} (c : α → β → ℝ) (X : ι → α) (Y : κ → β) :
    Matrix ι κ ℝ :=
  fun i j ↦ c (X i) (Y j)

/-- Definitional unfolding of `groundCostMatrix`. -/
theorem groundCostMatrix_def {ι κ α β : Type*} (c : α → β → ℝ) (X : ι → α) (Y : κ → β) :
    groundCostMatrix c X Y = fun i j ↦ c (X i) (Y j) := rfl

/-- Entrywise evaluation of `groundCostMatrix`. -/
@[simp, grind =]
theorem groundCostMatrix_apply {ι κ α β : Type*} (c : α → β → ℝ) (X : ι → α) (Y : κ → β)
    (i : ι) (j : κ) :
    groundCostMatrix c X Y i j = c (X i) (Y j) := rfl

/-- When the ground cost $c$ is symmetric, $C(X, Y)^\top = C(Y, X)$. -/
theorem groundCostMatrix_transpose_of_symm {ι κ α : Type*} {c : α → α → ℝ}
    (hc : ∀ x y, c x y = c y x) (X : ι → α) (Y : κ → α) :
    (groundCostMatrix c X Y).transpose = groundCostMatrix c Y X := by
  ext j i
  exact hc (X i) (Y j)

/-- Uniform weight vector of total mass $m_\aa$: $(\uu_n(m_\aa))_i = m_\aa / n$
(`intro.tex:100`, `appendix.tex:75-78`). -/
noncomputable def scaledUniformWeight (mass : ℝ) (n : ℕ) : Fin n → ℝ :=
  fun _ ↦ mass / (n : ℝ)

/-- Definitional unfolding of `scaledUniformWeight`. -/
theorem scaledUniformWeight_def (mass : ℝ) (n : ℕ) :
    scaledUniformWeight mass n = fun _ ↦ mass / (n : ℝ) := rfl

/-- Entrywise evaluation of `scaledUniformWeight`. -/
@[simp, grind =]
theorem scaledUniformWeight_apply (mass : ℝ) (n : ℕ) (i : Fin n) :
    scaledUniformWeight mass n i = mass / (n : ℝ) := rfl

/-- Uniform probability weight vector $\uu_n = (1/n, \dots, 1/n) \in \mathbb{R}^n$
(`minibatch.tex:11, 21`). -/
noncomputable def uniformWeight (n : ℕ) : Fin n → ℝ :=
  scaledUniformWeight 1 n

/-- Definitional unfolding of `uniformWeight`. -/
theorem uniformWeight_def (n : ℕ) :
    uniformWeight n = fun _ ↦ 1 / (n : ℝ) := rfl

/-- Entrywise evaluation of `uniformWeight`. -/
@[simp, grind =]
theorem uniformWeight_apply (n : ℕ) (i : Fin n) :
    uniformWeight n i = 1 / (n : ℝ) := rfl

/-- `uniformWeight n` is `scaledUniformWeight 1 n`. -/
theorem uniformWeight_eq_scaledUniformWeight (n : ℕ) :
    uniformWeight n = scaledUniformWeight 1 n := rfl

/-- For $n \ge 1$, the total mass of `scaledUniformWeight mass n` is `mass`. -/
theorem vectorMass_scaledUniformWeight (mass : ℝ) {n : ℕ} (hn : 0 < n) :
    vectorMass (scaledUniformWeight mass n) = mass := by
  simp only [vectorMass_def, scaledUniformWeight_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ mass (Nat.cast_ne_zero.mpr hn.ne')

/-- For $n \ge 1$, the total mass of `uniformWeight n` is $1$. -/
theorem vectorMass_uniformWeight {n : ℕ} (hn : 0 < n) :
    vectorMass (uniformWeight n) = 1 :=
  vectorMass_scaledUniformWeight 1 hn

/-- Every entry of `uniformWeight n` is nonnegative. -/
theorem uniformWeight_nonneg (n : ℕ) (i : Fin n) :
    0 ≤ uniformWeight n i := by
  rw [uniformWeight_apply]
  positivity

/-- For $n \ge 1$, every entry of `uniformWeight n` is strictly positive. -/
theorem uniformWeight_pos {n : ℕ} (hn : 0 < n) (i : Fin n) :
    0 < uniformWeight n i := by
  rw [uniformWeight_apply]
  positivity

/-- Subsample $X_I = X \circ I : \mathrm{Fin}\,m \to \alpha$ indexed by an $m$-tuple without
replacement $I : \mathrm{Fin}\,m \hookrightarrow \mathrm{Fin}\,n$ (`minibatch.tex:17-24`). -/
def extractMinibatch {m n : ℕ} {α : Type*} (X : Fin n → α) (I : Fin m ↪ Fin n) :
    Fin m → α :=
  fun r ↦ X (I r)

/-- Definitional unfolding of `extractMinibatch`. -/
theorem extractMinibatch_def {m n : ℕ} {α : Type*} (X : Fin n → α) (I : Fin m ↪ Fin n) :
    extractMinibatch X I = fun r ↦ X (I r) := rfl

/-- Entrywise evaluation of `extractMinibatch`. -/
@[simp, grind =]
theorem extractMinibatch_apply {m n : ℕ} {α : Type*} (X : Fin n → α) (I : Fin m ↪ Fin n)
    (r : Fin m) :
    extractMinibatch X I r = X (I r) := rfl

/-- Selection/restriction matrix $Q_I \in \mathbb{R}^{m \times n}$ with $(Q_I)_{r, i} = 1$ if
$I(r) = i$ and $0$ otherwise (`appendix.tex:35-39`). -/
def selectionMatrix {m n : ℕ} (I : Fin m ↪ Fin n) : Matrix (Fin m) (Fin n) ℝ :=
  fun r i ↦ if I r = i then 1 else 0

/-- Definitional unfolding of `selectionMatrix`. -/
theorem selectionMatrix_def {m n : ℕ} (I : Fin m ↪ Fin n) :
    selectionMatrix I = fun r i ↦ if I r = i then 1 else 0 := rfl

/-- Entrywise evaluation of `selectionMatrix`. -/
@[simp, grind =]
theorem selectionMatrix_apply {m n : ℕ} (I : Fin m ↪ Fin n) (r : Fin m) (i : Fin n) :
    selectionMatrix I r i = if I r = i then 1 else 0 := rfl

/-- Lifted $n \times n$ minibatch transport plan $\Pi_{I, J} = Q_I^\top \Pi^m_{I, J} Q_J$
(`\label{eq:minibatchTPlifted}`, `appendix.tex:34`). -/
def liftMinibatchPlan {m n : ℕ} (I J : Fin m ↪ Fin n)
    (Pm : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (selectionMatrix I).transpose * Pm * selectionMatrix J

/-- Definitional unfolding of `liftMinibatchPlan`. -/
theorem liftMinibatchPlan_def {m n : ℕ} (I J : Fin m ↪ Fin n)
    (Pm : Matrix (Fin m) (Fin m) ℝ) :
    liftMinibatchPlan I J Pm = (selectionMatrix I).transpose * Pm * selectionMatrix J := rfl

/-- Population minibatch expectation for a general two-sample minibatch kernel
$K : (\mathrm{Fin}\,m \to \alpha) \to (\mathrm{Fin}\,m \to \beta) \to \mathbb{R}$
(`\label{def:expectationMinibatch}`, `minibatch.tex:37-41`). -/
noncomputable def expectedMinibatchKernel {m : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (K : (Fin m → α) → (Fin m → β) → ℝ)
    (μ : Measure α) (ν : Measure β) : ℝ :=
  ∫ p : (Fin m → α) × (Fin m → β), K p.1 p.2
    ∂((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ ν))

/-- Definitional unfolding of `expectedMinibatchKernel`. -/
theorem expectedMinibatchKernel_def {m : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (K : (Fin m → α) → (Fin m → β) → ℝ)
    (μ : Measure α) (ν : Measure β) :
    expectedMinibatchKernel K μ ν =
      ∫ p : (Fin m → α) × (Fin m → β), K p.1 p.2
        ∂((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ ν)) := rfl

/-- Complete two-sample U-statistic minibatch estimator for a general kernel $K$
(`\label{def:minibatch_wasserstein}`, `\label{def:discrete}`, `minibatch.tex:19-23`). -/
noncomputable def completeMinibatchKernel {m n : ℕ} {α β : Type*}
    (K : (Fin m → α) → (Fin m → β) → ℝ)
    (X : Fin n → α) (Y : Fin n → β) : ℝ :=
  ((Fintype.card (Fin m ↪ Fin n) : ℝ) ^ 2)⁻¹ *
    ∑ I : Fin m ↪ Fin n, ∑ J : Fin m ↪ Fin n,
      K (extractMinibatch X I) (extractMinibatch Y J)

/-- Definitional unfolding of `completeMinibatchKernel`. -/
theorem completeMinibatchKernel_def {m n : ℕ} {α β : Type*}
    (K : (Fin m → α) → (Fin m → β) → ℝ)
    (X : Fin n → α) (Y : Fin n → β) :
    completeMinibatchKernel K X Y =
      ((Fintype.card (Fin m ↪ Fin n) : ℝ) ^ 2)⁻¹ *
        ∑ I : Fin m ↪ Fin n, ∑ J : Fin m ↪ Fin n,
          K (extractMinibatch X I) (extractMinibatch Y J) := rfl

/-- Pair of minibatch $m$-tuples without replacement $(I, J) \in \Gamma := \mathcal{P}_m \times
\mathcal{P}_m$ (`\label{def:sub_discrete}`, `\label{def:AVG_OT_plan}`, `minibatch.tex:49-50`,
`appendix.tex:54-55`). -/
@[ext]
structure MinibatchIndexPair (m n : ℕ) where
  /-- Source minibatch index embedding $I \in \mathcal{P}_m$. -/
  fst : Fin m ↪ Fin n
  /-- Target minibatch index embedding $J \in \mathcal{P}_m$. -/
  snd : Fin m ↪ Fin n
  deriving DecidableEq

/-- Canonical equivalence between `MinibatchIndexPair m n` and `(Fin m ↪ Fin n) × (Fin m ↪ Fin n)`.
-/
def MinibatchIndexPair.equivProd (m n : ℕ) :
    MinibatchIndexPair m n ≃ (Fin m ↪ Fin n) × (Fin m ↪ Fin n) where
  toFun p := (p.fst, p.snd)
  invFun q := ⟨q.1, q.2⟩
  left_inv p := by cases p; rfl
  right_inv q := by cases q; rfl

@[simp, grind =]
theorem MinibatchIndexPair.equivProd_apply {m n : ℕ} (p : MinibatchIndexPair m n) :
    MinibatchIndexPair.equivProd m n p = (p.fst, p.snd) := rfl

@[simp, grind =]
theorem MinibatchIndexPair.equivProd_symm_apply {m n : ℕ}
    (q : (Fin m ↪ Fin n) × (Fin m ↪ Fin n)) :
    (MinibatchIndexPair.equivProd m n).symm q = ⟨q.1, q.2⟩ := rfl

/-- Finite-type structure on `MinibatchIndexPair m n` (`\Gamma = \mathcal{P}_m \times
\mathcal{P}_m`). -/
noncomputable instance instFintypeMinibatchIndexPair (m n : ℕ) :
    Fintype (MinibatchIndexPair m n) :=
  Fintype.ofEquiv ((Fin m ↪ Fin n) × (Fin m ↪ Fin n)) (MinibatchIndexPair.equivProd m n).symm

/-- Cardinality $|\Gamma| = |\mathrm{Fin}\,m \hookrightarrow \mathrm{Fin}\,n|^2$. -/
@[simp, grind =]
theorem card_minibatchIndexPair (m n : ℕ) :
    Fintype.card (MinibatchIndexPair m n) = Fintype.card (Fin m ↪ Fin n) ^ 2 := by
  rw [Fintype.card_congr (MinibatchIndexPair.equivProd m n), Fintype.card_prod, sq]

/-- `MinibatchIndexPair m n` is nonempty whenever `Fin m ↪ Fin n` is nonempty ($m \le n$). -/
instance instNonemptyMinibatchIndexPair {m n : ℕ} [h : Nonempty (Fin m ↪ Fin n)] :
    Nonempty (MinibatchIndexPair m n) :=
  ⟨⟨h.some, h.some⟩⟩

/-- Canonical discrete measurable-space structure on the finite minibatch index-pair space
`MinibatchIndexPair m n`. -/
instance instMeasurableSpaceMinibatchIndexPair (m n : ℕ) :
    MeasurableSpace (MinibatchIndexPair m n) := ⊤

/-- Every subset of `MinibatchIndexPair m n` is measurable (`DiscreteMeasurableSpace`). -/
instance instDiscreteMeasurableSpaceMinibatchIndexPair (m n : ℕ) :
    DiscreteMeasurableSpace (MinibatchIndexPair m n) := ⟨fun _ ↦ trivial⟩

/-- Incomplete (subsampled) two-sample minibatch estimator for a general kernel $K$
(`\label{def:sub_discrete}`, `minibatch.tex:45-53`). -/
noncomputable def incompleteMinibatchKernel {m n k : ℕ} {α β : Type*}
    (K : (Fin m → α) → (Fin m → β) → ℝ)
    (X : Fin n → α) (Y : Fin n → β)
    (D : Fin k → MinibatchIndexPair m n) : ℝ :=
  (k : ℝ)⁻¹ * ∑ r : Fin k,
    K (extractMinibatch X (D r).fst) (extractMinibatch Y (D r).snd)

/-- Definitional unfolding of `incompleteMinibatchKernel`. -/
theorem incompleteMinibatchKernel_def {m n k : ℕ} {α β : Type*}
    (K : (Fin m → α) → (Fin m → β) → ℝ)
    (X : Fin n → α) (Y : Fin n → β)
    (D : Fin k → MinibatchIndexPair m n) :
    incompleteMinibatchKernel K X Y D =
      (k : ℝ)⁻¹ * ∑ r : Fin k,
        K (extractMinibatch X (D r).fst) (extractMinibatch Y (D r).snd) := rfl

/-- Population minibatch OT expectation for a single-matrix cost functional $h$
(`\label{def:expectationMinibatch}`, `minibatch.tex:37-41`):
$$E_h =
  \mathbb{E}_{(X, Y) \sim \mu^{\otimes m} \otimes \nu^{\otimes m}}[h(\uu_m, \uu_m, C(X, Y))].$$ -/
noncomputable def expectedMinibatchOT {m : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (h : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → ℝ)
    (c : α → β → ℝ) (μ : Measure α) (ν : Measure β) : ℝ :=
  expectedMinibatchKernel
    (fun xm ym ↦ h (uniformWeight m) (uniformWeight m) (groundCostMatrix c xm ym)) μ ν

/-- Definitional unfolding of `expectedMinibatchOT`. -/
theorem expectedMinibatchOT_def {m : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (h : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → ℝ)
    (c : α → β → ℝ) (μ : Measure α) (ν : Measure β) :
    expectedMinibatchOT h c μ ν =
      ∫ p : (Fin m → α) × (Fin m → β),
        h (uniformWeight m) (uniformWeight m) (groundCostMatrix c p.1 p.2)
          ∂((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin m ↦ ν)) := rfl

/-- Representation of `expectedMinibatchOT` via `expectedMinibatchKernel`. -/
theorem expectedMinibatchOT_eq_expectedMinibatchKernel {m : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (h : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → ℝ)
    (c : α → β → ℝ) (μ : Measure α) (ν : Measure β) :
    expectedMinibatchOT h c μ ν =
      expectedMinibatchKernel
        (fun xm ym ↦ h (uniformWeight m) (uniformWeight m) (groundCostMatrix c xm ym)) μ ν := rfl

/-- Complete minibatch OT two-sample U-statistic estimator
(`\label{def:minibatch_wasserstein}`, `\label{def:discrete}`, `minibatch.tex:19-23`). -/
noncomputable def completeMinibatchOT {m n : ℕ} {α β : Type*}
    (h : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → ℝ)
    (c : α → β → ℝ) (X : Fin n → α) (Y : Fin n → β) : ℝ :=
  completeMinibatchKernel
    (fun xm ym ↦ h (uniformWeight m) (uniformWeight m) (groundCostMatrix c xm ym)) X Y

/-- Definitional unfolding of `completeMinibatchOT`. -/
theorem completeMinibatchOT_def {m n : ℕ} {α β : Type*}
    (h : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → ℝ)
    (c : α → β → ℝ) (X : Fin n → α) (Y : Fin n → β) :
    completeMinibatchOT h c X Y =
      ((Fintype.card (Fin m ↪ Fin n) : ℝ) ^ 2)⁻¹ *
        ∑ I : Fin m ↪ Fin n, ∑ J : Fin m ↪ Fin n,
          h (uniformWeight m) (uniformWeight m)
            (groundCostMatrix c (extractMinibatch X I) (extractMinibatch Y J)) := rfl

/-- Representation of `completeMinibatchOT` via `completeMinibatchKernel`. -/
theorem completeMinibatchOT_eq_completeMinibatchKernel {m n : ℕ} {α β : Type*}
    (h : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → ℝ)
    (c : α → β → ℝ) (X : Fin n → α) (Y : Fin n → β) :
    completeMinibatchOT h c X Y =
      completeMinibatchKernel
        (fun xm ym ↦ h (uniformWeight m) (uniformWeight m) (groundCostMatrix c xm ym)) X Y := rfl

/-- Incomplete (subsampled) minibatch OT estimator (`\label{def:sub_discrete}`,
`minibatch.tex:45-53`). -/
noncomputable def incompleteMinibatchOT {m n k : ℕ} {α β : Type*}
    (h : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → ℝ)
    (c : α → β → ℝ) (X : Fin n → α) (Y : Fin n → β)
    (D : Fin k → MinibatchIndexPair m n) : ℝ :=
  incompleteMinibatchKernel
    (fun xm ym ↦ h (uniformWeight m) (uniformWeight m) (groundCostMatrix c xm ym)) X Y D

/-- Definitional unfolding of `incompleteMinibatchOT`. -/
theorem incompleteMinibatchOT_def {m n k : ℕ} {α β : Type*}
    (h : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → ℝ)
    (c : α → β → ℝ) (X : Fin n → α) (Y : Fin n → β)
    (D : Fin k → MinibatchIndexPair m n) :
    incompleteMinibatchOT h c X Y D =
      (k : ℝ)⁻¹ * ∑ r : Fin k,
        h (uniformWeight m) (uniformWeight m)
          (groundCostMatrix c (extractMinibatch X (D r).fst) (extractMinibatch Y (D r).snd)) := rfl

/-- Representation of `incompleteMinibatchOT` via `incompleteMinibatchKernel`. -/
theorem incompleteMinibatchOT_eq_incompleteMinibatchKernel {m n k : ℕ} {α β : Type*}
    (h : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → ℝ)
    (c : α → β → ℝ) (X : Fin n → α) (Y : Fin n → β)
    (D : Fin k → MinibatchIndexPair m n) :
    incompleteMinibatchOT h c X Y D =
      incompleteMinibatchKernel
        (fun xm ym ↦ h (uniformWeight m) (uniformWeight m) (groundCostMatrix c xm ym)) X Y D := rfl

/-- Minibatch Unbalanced Sinkhorn Divergence kernel on $m$-samples $X_m, Y_m : \mathrm{Fin}\,m \to
\alpha$, evaluating the cross and self ground cost matrices $C(X_m, Y_m)$, $C(X_m, X_m)$, and
$C(Y_m, Y_m)$ (`related_work.tex:60-63`, `minibatch.tex:19`). -/
noncomputable def minibatchSinkhornKernel (m : ℕ) {α : Type*}
    (φ : ℝ → ℝ) (τ ε : ℝ) (c : α → α → ℝ)
    (xm ym : Fin m → α) : ℝ :=
  unbalancedSinkhornDiv φ τ ε (uniformWeight m) (uniformWeight m)
    (groundCostMatrix c xm ym) (groundCostMatrix c xm xm) (groundCostMatrix c ym ym)

/-- Definitional unfolding of `minibatchSinkhornKernel`. -/
theorem minibatchSinkhornKernel_def (m : ℕ) {α : Type*}
    (φ : ℝ → ℝ) (τ ε : ℝ) (c : α → α → ℝ) :
    minibatchSinkhornKernel m φ τ ε c =
      fun xm ym ↦ unbalancedSinkhornDiv φ τ ε (uniformWeight m) (uniformWeight m)
        (groundCostMatrix c xm ym) (groundCostMatrix c xm xm) (groundCostMatrix c ym ym) := rfl

/-- Pointwise evaluation of `minibatchSinkhornKernel`. -/
@[simp, grind =]
theorem minibatchSinkhornKernel_apply (m : ℕ) {α : Type*}
    (φ : ℝ → ℝ) (τ ε : ℝ) (c : α → α → ℝ) (xm ym : Fin m → α) :
    minibatchSinkhornKernel m φ τ ε c xm ym =
      unbalancedSinkhornDiv φ τ ε (uniformWeight m) (uniformWeight m)
        (groundCostMatrix c xm ym) (groundCostMatrix c xm xm) (groundCostMatrix c ym ym) := rfl

/-- Population minibatch Unbalanced Sinkhorn Divergence expectation $E_{S_\phi^{\tau, \varepsilon}}$
(`\label{def:expectationMinibatch}`, `minibatch.tex:37-41`). -/
noncomputable def expectedMinibatchSinkhorn (m : ℕ) {α : Type*} [MeasurableSpace α]
    (φ : ℝ → ℝ) (τ ε : ℝ) (c : α → α → ℝ) (μ ν : Measure α) : ℝ :=
  expectedMinibatchKernel (minibatchSinkhornKernel m φ τ ε c) μ ν

/-- Definitional unfolding of `expectedMinibatchSinkhorn`. -/
theorem expectedMinibatchSinkhorn_def (m : ℕ) {α : Type*} [MeasurableSpace α]
    (φ : ℝ → ℝ) (τ ε : ℝ) (c : α → α → ℝ) (μ ν : Measure α) :
    expectedMinibatchSinkhorn m φ τ ε c μ ν =
      expectedMinibatchKernel (minibatchSinkhornKernel m φ τ ε c) μ ν := rfl

/-- Complete minibatch Unbalanced Sinkhorn Divergence U-statistic $\bar{S}_{\phi, c}^{\tau,
\varepsilon, m}(X, Y)$ (`\label{def:minibatch_wasserstein}`, `minibatch.tex:19-23`). -/
noncomputable def completeMinibatchSinkhorn (m : ℕ) {n : ℕ} {α : Type*}
    (φ : ℝ → ℝ) (τ ε : ℝ) (c : α → α → ℝ) (X Y : Fin n → α) : ℝ :=
  completeMinibatchKernel (minibatchSinkhornKernel m φ τ ε c) X Y

/-- Definitional unfolding of `completeMinibatchSinkhorn`. -/
theorem completeMinibatchSinkhorn_def (m : ℕ) {n : ℕ} {α : Type*}
    (φ : ℝ → ℝ) (τ ε : ℝ) (c : α → α → ℝ) (X Y : Fin n → α) :
    completeMinibatchSinkhorn m φ τ ε c X Y =
      completeMinibatchKernel (minibatchSinkhornKernel m φ τ ε c) X Y := rfl

/-- Incomplete (subsampled) minibatch Unbalanced Sinkhorn Divergence estimator
$\widetilde{S}_{k, c}^m(X, Y; D_k)$ (`\label{def:sub_discrete}`, `minibatch.tex:45-53`). -/
noncomputable def incompleteMinibatchSinkhorn (m : ℕ) {n k : ℕ} {α : Type*}
    (φ : ℝ → ℝ) (τ ε : ℝ) (c : α → α → ℝ) (X Y : Fin n → α)
    (D : Fin k → MinibatchIndexPair m n) : ℝ :=
  incompleteMinibatchKernel (minibatchSinkhornKernel m φ τ ε c) X Y D

/-- Definitional unfolding of `incompleteMinibatchSinkhorn`. -/
theorem incompleteMinibatchSinkhorn_def (m : ℕ) {n k : ℕ} {α : Type*}
    (φ : ℝ → ℝ) (τ ε : ℝ) (c : α → α → ℝ) (X Y : Fin n → α)
    (D : Fin k → MinibatchIndexPair m n) :
    incompleteMinibatchSinkhorn m φ τ ε c X Y D =
      incompleteMinibatchKernel (minibatchSinkhornKernel m φ τ ε c) X Y D := rfl

/-- Averaged minibatch transport plan matrix (`\label{def:AVG_OT_plan}`, `\label{eq:pim}`,
`appendix.tex:44-56`):
$$\overline{\Pi}^m(\XX, \YY) = |\mathrm{Fin}\,m \hookrightarrow \mathrm{Fin}\,n|^{-2}
  \sum_{I : \mathrm{Fin}\,m \hookrightarrow \mathrm{Fin}\,n}
  \sum_{J : \mathrm{Fin}\,m \hookrightarrow \mathrm{Fin}\,n}
  Q_I^\top \Pi^m_{I, J} Q_J.$$ -/
noncomputable def averagedMinibatchPlan {m n : ℕ}
    (planSolver : (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((Fintype.card (Fin m ↪ Fin n) : ℝ) ^ 2)⁻¹ •
    ∑ I : Fin m ↪ Fin n, ∑ J : Fin m ↪ Fin n,
      liftMinibatchPlan I J (planSolver I J)

/-- Definitional unfolding of `averagedMinibatchPlan`. -/
theorem averagedMinibatchPlan_def {m n : ℕ}
    (planSolver : (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → Matrix (Fin m) (Fin m) ℝ) :
    averagedMinibatchPlan planSolver =
      ((Fintype.card (Fin m ↪ Fin n) : ℝ) ^ 2)⁻¹ •
        ∑ I : Fin m ↪ Fin n, ∑ J : Fin m ↪ Fin n,
          liftMinibatchPlan I J (planSolver I J) := rfl

/-- Entrywise evaluation of `averagedMinibatchPlan`. -/
theorem averagedMinibatchPlan_apply {m n : ℕ}
    (planSolver : (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin n) :
    averagedMinibatchPlan planSolver i j =
      ((Fintype.card (Fin m ↪ Fin n) : ℝ) ^ 2)⁻¹ *
        ∑ I : Fin m ↪ Fin n, ∑ J : Fin m ↪ Fin n,
          liftMinibatchPlan I J (planSolver I J) i j := by
  simp only [averagedMinibatchPlan_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-- Incomplete (subsampled) minibatch transport plan (`\label{def:AVG_OT_plan}`,
`\label{def:sub_discrete}`, `minibatch.tex:50-53`, `appendix.tex:52-56`):
$$\widetilde{\Pi}_k^m(\XX, \YY; D_k) = \frac{1}{k} \sum_{r : \mathrm{Fin}\,k}
  Q_{(D_k r).\mathrm{fst}}^\top \Pi^m_{(D_k r).\mathrm{fst}, (D_k r).\mathrm{snd}}
  Q_{(D_k r).\mathrm{snd}}.$$ -/
noncomputable def incompleteMinibatchPlan {m n k : ℕ}
    (planSolver : (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (D : Fin k → MinibatchIndexPair m n) :
    Matrix (Fin n) (Fin n) ℝ :=
  (k : ℝ)⁻¹ • ∑ r : Fin k,
    liftMinibatchPlan (D r).fst (D r).snd (planSolver (D r).fst (D r).snd)

/-- Definitional unfolding of `incompleteMinibatchPlan`. -/
theorem incompleteMinibatchPlan_def {m n k : ℕ}
    (planSolver : (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (D : Fin k → MinibatchIndexPair m n) :
    incompleteMinibatchPlan planSolver D =
      (k : ℝ)⁻¹ • ∑ r : Fin k,
        liftMinibatchPlan (D r).fst (D r).snd (planSolver (D r).fst (D r).snd) := rfl

/-- Entrywise evaluation of `incompleteMinibatchPlan`. -/
theorem incompleteMinibatchPlan_apply {m n k : ℕ}
    (planSolver : (Fin m ↪ Fin n) → (Fin m ↪ Fin n) → Matrix (Fin m) (Fin m) ℝ)
    (D : Fin k → MinibatchIndexPair m n) (i j : Fin n) :
    incompleteMinibatchPlan planSolver D i j =
      (k : ℝ)⁻¹ * ∑ r : Fin k,
        liftMinibatchPlan (D r).fst (D r).snd (planSolver (D r).fst (D r).snd) i j := by
  simp only [incompleteMinibatchPlan_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

/-! ### 5. Joint Unbalanced Minibatch Optimal Transport (JUMBOT) for Domain Adaptation -/

/-- JUMBOT joint domain-adaptation transfer cost between a labeled source sample $(x_s, y_s)$ and a
target sample $x_t$ (`\label{def:jdot}`, `domain_adaptation.tex:60-66`):
$$c_{\mathrm{JUMBOT}}(g_s, g_t, f; \eta_1, \eta_2)((x_s, y_s), x_t) =
  \eta_1 \|g_s(x_s) - g_t(x_t)\|^2 + \eta_2 \mathcal{L}(y_s, f(g_t(x_t))).$$ -/
def jumbotGroundCost {α_s α_t Y Z E : Type*} [SeminormedAddCommGroup E]
    (g_s : α_s → E) (g_t : α_t → E) (f : E → Z) (loss : Y → Z → ℝ)
    (η₁ η₂ : ℝ) (s : α_s × Y) (x_t : α_t) : ℝ :=
  η₁ * ‖g_s s.1 - g_t x_t‖ ^ 2 + η₂ * loss s.2 (f (g_t x_t))

/-- Definitional unfolding of `jumbotGroundCost`. -/
theorem jumbotGroundCost_def {α_s α_t Y Z E : Type*} [SeminormedAddCommGroup E]
    (g_s : α_s → E) (g_t : α_t → E) (f : E → Z) (loss : Y → Z → ℝ)
    (η₁ η₂ : ℝ) :
    jumbotGroundCost g_s g_t f loss η₁ η₂ =
      fun s x_t ↦ η₁ * ‖g_s s.1 - g_t x_t‖ ^ 2 + η₂ * loss s.2 (f (g_t x_t)) := rfl

/-- Pointwise evaluation of `jumbotGroundCost`. -/
@[simp, grind =]
theorem jumbotGroundCost_apply {α_s α_t Y Z E : Type*} [SeminormedAddCommGroup E]
    (g_s : α_s → E) (g_t : α_t → E) (f : E → Z) (loss : Y → Z → ℝ)
    (η₁ η₂ : ℝ) (s : α_s × Y) (x_t : α_t) :
    jumbotGroundCost g_s g_t f loss η₁ η₂ s x_t =
      η₁ * ‖g_s s.1 - g_t x_t‖ ^ 2 + η₂ * loss s.2 (f (g_t x_t)) := rfl

/-- JUMBOT domain-adaptation objective combining empirical source classification risk and the
$\eta_3$-weighted incomplete minibatch UOT discrepancy with ground cost `jumbotGroundCost`
(`\label{def:jdot}`, `domain_adaptation.tex:67-70`). -/
noncomputable def jumbotObjective {m n k : ℕ} {α_s α_t Y Z E : Type*} [SeminormedAddCommGroup E]
    (φ : ℝ → ℝ) (τ ε : ℝ)
    (g_s : α_s → E) (g_t : α_t → E) (f : E → Z) (loss : Y → Z → ℝ)
    (η₁ η₂ η₃ : ℝ)
    (X_s : Fin n → α_s × Y) (X_t : Fin n → α_t)
    (D : Fin k → MinibatchIndexPair m n) : ℝ :=
  (∑ i : Fin n, loss (X_s i).2 (f (g_s (X_s i).1))) +
    η₃ * incompleteMinibatchOT (uotValue φ τ ε)
      (jumbotGroundCost g_s g_t f loss η₁ η₂) X_s X_t D

/-- Definitional unfolding of `jumbotObjective`. -/
theorem jumbotObjective_def {m n k : ℕ} {α_s α_t Y Z E : Type*} [SeminormedAddCommGroup E]
    (φ : ℝ → ℝ) (τ ε : ℝ)
    (g_s : α_s → E) (g_t : α_t → E) (f : E → Z) (loss : Y → Z → ℝ)
    (η₁ η₂ η₃ : ℝ)
    (X_s : Fin n → α_s × Y) (X_t : Fin n → α_t)
    (D : Fin k → MinibatchIndexPair m n) :
    jumbotObjective φ τ ε g_s g_t f loss η₁ η₂ η₃ X_s X_t D =
      (∑ i : Fin n, loss (X_s i).2 (f (g_s (X_s i).1))) +
        η₃ * incompleteMinibatchOT (uotValue φ τ ε)
          (jumbotGroundCost g_s g_t f loss η₁ η₂) X_s X_t D := rfl

end Papers.arxiv_2103_03606
