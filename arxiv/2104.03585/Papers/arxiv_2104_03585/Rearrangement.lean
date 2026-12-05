module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, Andreas G.
   Tolias, "An alternative approach to sharp $L^1$ estimates for the dyadic maximal operator",
   arXiv:2104.03585 (v2), https://arxiv.org/abs/2104.03585. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.MeasureTheory.Function.Equimeasurable
public import PaperLib.MeasureTheory.Function.PseudoRearrangement
public import Papers.arxiv_2104_03585.Trees

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Order.Monotone

/-!
# Left-Continuous Decreasing Rearrangement, Maximal Bound, and Symmetrization Principle

Formalizes Section 2 (rearrangement properties, Nikolidakis's maximal rearrangement bound at lines
267–270, and the Nikolidakis–Melas symmetrization principle, Theorem 2.3 / `\label{T3}` at lines
274–281) of Eleftherios N. Nikolidakis and Andreas G. Tolias,
*An alternative approach to sharp $L^1$ estimates for the dyadic maximal operator*
(`arXiv:2104.03585v2`).

## Main declarations

* `leftDecreasingRearrangement`: $\phi^*(t) = \inf\{y > 0 : \mu(\{x : |\phi(x)| > y\}) < t\}$ on
  $(0, 1]$, proven antitone, left-continuous on $(0, 1]$, almost-everywhere equal to
  `MeasureTheory.decreasingRearrangementReal`, and equimeasurable with $|\phi|$ on $(0, 1]$.
* `tendsto_leftDecreasingRearrangement_nhdsGT_zero` and `leftDecreasingRearrangement_one`:
  boundary limits $\lim_{t \to 0^+} \phi^*(t) = \|\phi\|_\infty$ and
  $\phi^*(1) = \mathrm{ess\,inf}_X |\phi|$.
* `ae_dyadicTreeMaximal_lt_top` and `leftDecreasingRearrangement_dyadicTreeMaximal_le`:
  a.e. finiteness of $\mathcal{M}_{\mathcal{T}}\phi$ and Nikolidakis's inequality
  $(\mathcal{M}_{\mathcal{T}}\phi)^*(t) \le \frac{1}{t}\int_0^t \phi^*(u)\,du$ for integrable
  $\phi \ge 0$ and all $t \in (0, 1]$.
* `monotoneENNReal`, `symmetrization_principle_le`, and `symmetrization_principle_real_le`:
  unconditional $\int^-$ upper bound and Bochner $\int$ corollary for Theorem `\ref{T3}`
  (Nikolidakis–Melas symmetrization principle) under standard Lean axioms.
-/

public section

open Filter intervalIntegral MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2104_03585

section LeftRearrangement

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The left-continuous decreasing rearrangement of $\phi : X \to \mathbb{R}$ with respect to
a probability measure $\mu$ (Section 2 of Nikolidakis–Tolias):
$\phi^*(t) = \inf\{y > 0 : \mu(\{x \in X : |\phi(x)| > y\}) < t\}$ for $t \in (0, 1]$. -/
@[expose] noncomputable def leftDecreasingRearrangement
    (μ : Measure X) (ϕ : X → ℝ) (t : ℝ) : ℝ :=
  sInf {y : ℝ | 0 < y ∧ μ {x | y < |ϕ x|} < ENNReal.ofReal t}

theorem leftDecreasingRearrangement_def (μ : Measure X) (ϕ : X → ℝ) (t : ℝ) :
    leftDecreasingRearrangement μ ϕ t =
      sInf {y : ℝ | 0 < y ∧ μ {x | y < |ϕ x|} < ENNReal.ofReal t} :=
  rfl

/-- Nonnegativity of `leftDecreasingRearrangement`. -/
theorem leftDecreasingRearrangement_nonneg (μ : Measure X) (ϕ : X → ℝ) (t : ℝ) :
    0 ≤ leftDecreasingRearrangement μ ϕ t :=
  Real.sInf_nonneg fun _ hy ↦ hy.1.le

/-- Any strict upper bound $y > 0$ with $\mu(\{|\phi| > y\}) < t$ bounds $\phi^*(t)$ from above. -/
lemma leftDecreasingRearrangement_le_of_measure_lt {ϕ : X → ℝ} {t y : ℝ}
    (hy0 : 0 < y) (hmeas : μ {x | y < |ϕ x|} < ENNReal.ofReal t) :
    leftDecreasingRearrangement μ ϕ t ≤ y :=
  csInf_le ⟨0, fun _ hz ↦ hz.1.le⟩ ⟨hy0, hmeas⟩

/-- On a probability space, for every measurable $\phi : X \to \mathbb{R}$ and $t > 0$, the
defining set $\{y > 0 : \mu(\{|\phi| > y\}) < t\}$ is nonempty. -/
lemma leftDecreasingRearrangement_set_nonempty [IsProbabilityMeasure μ]
    {ϕ : X → ℝ} (hmeas : Measurable ϕ) {t : ℝ} (ht : 0 < t) :
    {y : ℝ | 0 < y ∧ μ {x | y < |ϕ x|} < ENNReal.ofReal t}.Nonempty := by
  have hmeas_abs : Measurable (fun x ↦ |ϕ x|) := by
    simpa only [Real.norm_eq_abs] using hmeas.norm
  have hlim : Tendsto (fun n : ℕ ↦ μ {x | ((n : ℝ) + 1) < |ϕ x|}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop
      (s := fun n : ℕ ↦ {x | ((n : ℝ) + 1) < |ϕ x|})
      (fun _ ↦ (measurableSet_lt measurable_const hmeas_abs).nullMeasurableSet)
      (fun m n hmn x hx ↦ by
        simp only [mem_ofPred_eq] at hx ⊢
        have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
        linarith)
      ⟨0, measure_ne_top μ _⟩
    rwa [show ⋂ n : ℕ, {x | ((n : ℝ) + 1) < |ϕ x|} = ∅ from
      eq_empty_of_forall_notMem fun x hx ↦ by
        obtain ⟨n, hn⟩ := exists_nat_ge |ϕ x|
        have hmem := mem_iInter.mp hx n
        simp only [mem_ofPred_eq] at hmem
        linarith, measure_empty] at h
  obtain ⟨N, hN⟩ := ((tendsto_order.1 hlim).2 (ENNReal.ofReal t) (ENNReal.ofReal_pos.mpr ht)).exists
  exact ⟨(N : ℝ) + 1, by positivity, hN⟩

private lemma measure_setOf_abs_gt_eq_zero_of_gt_eLpNormEssSup
    {ϕ : X → ℝ} (hbdd : eLpNormEssSup ϕ μ < ⊤) {y : ℝ}
    (hy : (eLpNormEssSup ϕ μ).toReal < y) :
    μ {x | y < |ϕ x|} = 0 := by
  rw [← nonpos_iff_eq_zero]
  have hy0 : 0 < y := lt_of_le_of_lt ENNReal.toReal_nonneg hy
  have hsub : {x | y < |ϕ x|} ⊆ {x | eLpNormEssSup ϕ μ < ‖ϕ x‖ₑ} := by
    intro x hx
    rw [mem_ofPred_eq] at hx ⊢
    have hlt : eLpNormEssSup ϕ μ < ENNReal.ofReal y :=
      (ENNReal.lt_ofReal_iff_toReal_lt hbdd.ne).mpr hy
    exact hlt.trans (by
      simpa only [Real.eNorm_eq_ofReal_abs] using
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hy0.le).mpr hx)
  have hzero_ae : μ {x | eLpNormEssSup ϕ μ < ‖ϕ x‖ₑ} = 0 := by
    simpa only [not_le] using ae_iff.mp ae_le_eLpNormEssSup
  exact (measure_mono hsub).trans hzero_ae.le

/-- When $\|\phi\|_{L^\infty(\mu)} < \infty$ and $t > 0$,
$\phi^*(t) \le \|\phi\|_{L^\infty(\mu)}$. -/
lemma leftDecreasingRearrangement_le_eLpNormEssSup
    {ϕ : X → ℝ} (hbdd : eLpNormEssSup ϕ μ < ⊤) {t : ℝ} (ht : 0 < t) :
    leftDecreasingRearrangement μ ϕ t ≤ (eLpNormEssSup ϕ μ).toReal := by
  set M := (eLpNormEssSup ϕ μ).toReal
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hy0 : 0 < M + ε := by linarith [ENNReal.toReal_nonneg (a := eLpNormEssSup ϕ μ)]
  refine leftDecreasingRearrangement_le_of_measure_lt hy0 ?_
  rw [measure_setOf_abs_gt_eq_zero_of_gt_eLpNormEssSup hbdd (by linarith)]
  exact ENNReal.ofReal_pos.mpr ht

/-- Antitonicity of $\phi^*$ on $(0, \infty)$. -/
theorem leftDecreasingRearrangement_antitoneOn [IsProbabilityMeasure μ]
    {ϕ : X → ℝ} (hmeas : Measurable ϕ) :
    AntitoneOn (leftDecreasingRearrangement μ ϕ) (Ioi 0) := by
  intro s hs t _ hst
  refine csInf_le_csInf ⟨0, fun _ hy ↦ hy.1.le⟩
    (leftDecreasingRearrangement_set_nonempty (μ := μ) hmeas hs) ?_
  intro y hy
  exact ⟨hy.1, hy.2.trans_le (ENNReal.ofReal_le_ofReal hst)⟩

/-- Key characterization: for $t > 0$ and $y > 0$, $\phi^*(t) < y$ iff there exists $y' \in (0, y)$
with $\mu(\{|\phi| > y'\}) < t$. -/
lemma leftDecreasingRearrangement_lt_iff [IsProbabilityMeasure μ]
    {ϕ : X → ℝ} (hmeas : Measurable ϕ) {t y : ℝ} (ht : 0 < t) (_hy : 0 < y) :
    leftDecreasingRearrangement μ ϕ t < y ↔
      ∃ y' : ℝ, 0 < y' ∧ y' < y ∧ μ {x | y' < |ϕ x|} < ENNReal.ofReal t := by
  have hne := leftDecreasingRearrangement_set_nonempty (μ := μ) hmeas ht
  constructor
  · intro hlt
    rw [leftDecreasingRearrangement_def,
      csInf_lt_iff ⟨0, fun z hz ↦ (mem_ofPred_eq.mp hz).1.le⟩ hne] at hlt
    obtain ⟨y', hy'mem, hy'lt⟩ := hlt
    exact ⟨y', hy'mem.1, hy'lt, hy'mem.2⟩
  · rintro ⟨y', hy'0, hy'lt, hμ_lt⟩
    exact lt_of_le_of_lt (leftDecreasingRearrangement_le_of_measure_lt hy'0 hμ_lt) hy'lt

/-- Left-continuity of $\phi^*$ at every $t > 0$. -/
theorem leftDecreasingRearrangement_continuousWithinAt_Iic [IsProbabilityMeasure μ]
    {ϕ : X → ℝ} (hmeas : Measurable ϕ) {t : ℝ} (ht : 0 < t) :
    ContinuousWithinAt (leftDecreasingRearrangement μ ϕ) (Iic t) t := by
  have hanti := leftDecreasingRearrangement_antitoneOn (μ := μ) hmeas
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · refine mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, ht, fun s hs ↦ ?_⟩
    exact ha.trans_le (hanti hs.1 ht hs.2)
  · have hb0 : 0 < b := lt_of_le_of_lt (leftDecreasingRearrangement_nonneg μ ϕ t) hb
    obtain ⟨y', hy'0, hy'lt_b, hμ_lt⟩ := (leftDecreasingRearrangement_lt_iff hmeas ht hb0).mp hb
    obtain ⟨s₀, hs₀_gt, hs₀_lt⟩ := exists_between hμ_lt
    have hs₀_ne_top : s₀ ≠ ⊤ := (lt_of_lt_of_le hs₀_lt le_top).ne
    have hs₀_lt_t : s₀.toReal < t :=
      ((ENNReal.toReal_lt_toReal hs₀_ne_top ENNReal.ofReal_ne_top).mpr hs₀_lt).trans_eq
        (ENNReal.toReal_ofReal ht.le)
    refine mem_nhdsWithin.mpr ⟨Ioi s₀.toReal, isOpen_Ioi, hs₀_lt_t, fun s hs ↦ ?_⟩
    have hlt_s : μ {x | y' < |ϕ x|} < ENNReal.ofReal s := by
      calc μ {x | y' < |ϕ x|} < s₀ := hs₀_gt
        _ = ENNReal.ofReal s₀.toReal := (ENNReal.ofReal_toReal hs₀_ne_top).symm
        _ ≤ ENNReal.ofReal s := ENNReal.ofReal_le_ofReal hs.1.le
    exact (leftDecreasingRearrangement_le_of_measure_lt hy'0 hlt_s).trans_lt hy'lt_b

lemma decreasingRearrangementReal_le_leftDecreasingRearrangement [IsProbabilityMeasure μ]
    {ϕ : X → ℝ} (hmeas : Measurable ϕ) {t : ℝ} (ht : 0 < t) :
    decreasingRearrangementReal μ ϕ t ≤ leftDecreasingRearrangement μ ϕ t := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hy0 : 0 < leftDecreasingRearrangement μ ϕ t + ε := by
    linarith [leftDecreasingRearrangement_nonneg μ ϕ t]
  obtain ⟨y', hy'0, hy'lt, hμ⟩ :=
    (leftDecreasingRearrangement_lt_iff hmeas ht hy0).mp (by linarith)
  have hle_y' : decreasingRearrangementReal μ ϕ t ≤ y' := by
    rw [decreasingRearrangementReal_le_iff μ hmeas.aemeasurable ht hy'0.le,
      distributionFun_def, Measure.real]
    exact ((ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hμ.le).trans_eq
      (ENNReal.toReal_ofReal ht.le)
  linarith

lemma leftDecreasingRearrangement_le_decreasingRearrangementReal_of_lt [IsProbabilityMeasure μ]
    {ϕ : X → ℝ} (hmeas : Measurable ϕ) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    leftDecreasingRearrangement μ ϕ t ≤ decreasingRearrangementReal μ ϕ s := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set y := decreasingRearrangementReal μ ϕ s + ε
  have hy0 : 0 < y := by linarith [decreasingRearrangementReal_nonneg μ ϕ s]
  refine leftDecreasingRearrangement_le_of_measure_lt hy0 ?_
  have hdist : distributionFun μ ϕ y ≤ s := by
    rw [← decreasingRearrangementReal_le_iff μ hmeas.aemeasurable hs hy0.le]
    dsimp [y]; linarith
  rw [distributionFun_def, Measure.real] at hdist
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ _)).mpr (hdist.trans_lt hst)

/-- At every point $t > 0$ where `decreasingRearrangementReal μ ϕ` is continuous, $\phi^*(t)$
coincides with `decreasingRearrangementReal μ ϕ t`. -/
lemma leftDecreasingRearrangement_eq_decreasingRearrangementReal_of_continuousAt
    [IsProbabilityMeasure μ] {ϕ : X → ℝ} (hmeas : Measurable ϕ) {t : ℝ} (ht : 0 < t)
    (hcont : ContinuousAt (decreasingRearrangementReal μ ϕ) t) :
    leftDecreasingRearrangement μ ϕ t = decreasingRearrangementReal μ ϕ t := by
  refine le_antisymm ?_ (decreasingRearrangementReal_le_leftDecreasingRearrangement hmeas ht)
  have hlim : Tendsto (fun n : ℕ ↦ decreasingRearrangementReal μ ϕ (t - t / ((n : ℝ) + 2)))
      atTop (𝓝 (decreasingRearrangementReal μ ϕ t)) := by
    refine hcont.tendsto.comp ?_
    have hdiv : Tendsto (fun n : ℕ ↦ t / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
  refine ge_of_tendsto' hlim fun n ↦ ?_
  have hpos_d : 0 < t / ((n : ℝ) + 2) := by positivity
  have hlt_d : t / ((n : ℝ) + 2) < t := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  exact leftDecreasingRearrangement_le_decreasingRearrangementReal_of_lt hmeas
    (sub_pos.mpr hlt_d) (sub_lt_self t hpos_d)

/-- $\phi^*$ agrees almost everywhere on $(0, \infty)$ with `decreasingRearrangementReal μ ϕ`. -/
theorem leftDecreasingRearrangement_ae_eq_decreasingRearrangementReal [IsProbabilityMeasure μ]
    {ϕ : X → ℝ} (hmeas : Measurable ϕ) :
    leftDecreasingRearrangement μ ϕ =ᵐ[volume.restrict (Ioi 0)]
      decreasingRearrangementReal μ ϕ := by
  have hanti : AntitoneOn (decreasingRearrangementReal μ ϕ) (Ioi 0) :=
    antitoneOn_decreasingRearrangementReal μ hmeas.aemeasurable
  let g_ext : ℕ → ℝ → ℝ := fun k t ↦
    decreasingRearrangementReal μ ϕ (max t (1 / ((k : ℝ) + 1)))
  have hg_ext_anti : ∀ k : ℕ, Antitone (g_ext k) := fun k u v huv ↦ by
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact hanti (lt_max_of_lt_right hk_pos) (lt_max_of_lt_right hk_pos)
      (max_le_max huv le_rfl)
  have hnull : volume (⋃ k : ℕ, {t : ℝ | ¬ ContinuousAt (g_ext k) t}) = 0 :=
    measure_iUnion_null fun k ↦ (hg_ext_anti k).countable_not_continuousAt.measure_zero volume
  change ∀ᵐ t ∂volume.restrict (Ioi 0),
    leftDecreasingRearrangement μ ϕ t = decreasingRearrangementReal μ ϕ t
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.mono (compl_mem_ae_iff.mpr hnull) fun t ht ht0 ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt ht0
  have hcont_ext : ContinuousAt (g_ext k) t := by
    by_contra hnc
    exact ht (mem_iUnion.mpr ⟨k, hnc⟩)
  have hev_eq : g_ext k =ᶠ[𝓝 t] decreasingRearrangementReal μ ϕ := by
    filter_upwards [Ioi_mem_nhds hk] with s hs
    dsimp only [g_ext]
    rw [max_eq_left (le_of_lt hs)]
  have hcont : ContinuousAt (decreasingRearrangementReal μ ϕ) t := hcont_ext.congr hev_eq
  exact leftDecreasingRearrangement_eq_decreasingRearrangementReal_of_continuousAt hmeas ht0 hcont

/-- Measurability of `leftDecreasingRearrangement μ ϕ` on $\mathbb{R}$. -/
theorem measurable_leftDecreasingRearrangement [IsProbabilityMeasure μ]
    {ϕ : X → ℝ} (hmeas : Measurable ϕ) :
    Measurable (leftDecreasingRearrangement μ ϕ) := by
  have hanti_sub : Antitone (fun x : Ioi (0 : ℝ) ↦ leftDecreasingRearrangement μ ϕ x) :=
    fun x y hxy ↦ leftDecreasingRearrangement_antitoneOn hmeas x.2 y.2 hxy
  have hmeas_ext :
      Measurable (Function.extend (Subtype.val : Ioi (0 : ℝ) → ℝ)
        (fun x : Ioi (0 : ℝ) ↦ leftDecreasingRearrangement μ ϕ x) (fun _ ↦ (0 : ℝ))) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurable_extend
      hanti_sub.measurable measurable_const
  have heq : leftDecreasingRearrangement μ ϕ =
      Function.extend (Subtype.val : Ioi (0 : ℝ) → ℝ)
        (fun x : Ioi (0 : ℝ) ↦ leftDecreasingRearrangement μ ϕ x) (fun _ ↦ (0 : ℝ)) := by
    ext t
    by_cases ht : 0 < t
    · exact (Subtype.val_injective.extend_apply
        (fun x : Ioi (0 : ℝ) ↦ leftDecreasingRearrangement μ ϕ x) (fun _ ↦ (0 : ℝ)) ⟨t, ht⟩).symm
    · have ht_le : t ≤ 0 := not_lt.mp ht
      have hemp : {y : ℝ | 0 < y ∧ μ {x | y < |ϕ x|} < ENNReal.ofReal t} = ∅ := by
        ext y; simp [ENNReal.ofReal_of_nonpos ht_le]
      have hrhs : Function.extend (Subtype.val : Ioi (0 : ℝ) → ℝ)
          (fun x : Ioi (0 : ℝ) ↦ leftDecreasingRearrangement μ ϕ x) (fun _ ↦ (0 : ℝ)) t = 0 :=
        Function.extend_apply' _ _ _ (fun ⟨x, hx⟩ ↦ (ht (hx ▸ x.2)).elim)
      rw [leftDecreasingRearrangement_def, hemp, Real.sInf_empty, hrhs]
  rwa [heq]

/-- Equimeasurability of $\phi^*$ on $(0, 1]$ with $|\phi|$ on $X$. -/
theorem equimeasurable_leftDecreasingRearrangement [IsProbabilityMeasure μ]
    {ϕ : X → ℝ} (hmeas : Measurable ϕ) :
    Equimeasurable (fun t ↦ ENNReal.ofReal (leftDecreasingRearrangement μ ϕ t))
      (volume.restrict (Ioc 0 1)) (fun x ↦ ENNReal.ofReal |ϕ x|) μ := by
  set f : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |ϕ x|
  have hae := leftDecreasingRearrangement_ae_eq_decreasingRearrangementReal (μ := μ) hmeas
  have hae_Ioc : (fun t ↦ ENNReal.ofReal (leftDecreasingRearrangement μ ϕ t))
      =ᵐ[volume.restrict (Ioc 0 1)] (fun t ↦ μ.decreasingRearrangement f t) := by
    change ∀ᵐ t ∂volume.restrict (Ioc 0 1),
      ENNReal.ofReal (leftDecreasingRearrangement μ ϕ t) = μ.decreasingRearrangement f t
    change ∀ᵐ t ∂volume.restrict (Ioi 0),
      leftDecreasingRearrangement μ ϕ t = decreasingRearrangementReal μ ϕ t at hae
    rw [ae_restrict_iff' measurableSet_Ioc]
    rw [ae_restrict_iff' measurableSet_Ioi] at hae
    refine hae.mono fun t ht htIoc ↦ ?_
    rw [ht htIoc.1, decreasingRearrangementReal_def,
      ENNReal.ofReal_toReal
        (decreasingRearrangement_ofReal_abs_lt_top μ hmeas.aemeasurable htIoc.1).ne]
  refine (Equimeasurable.of_ae_eq hae_Ioc).trans ?_
  rw [equimeasurable_iff]
  intro c
  have hsub_Iic : {t : ℝ | c < μ.decreasingRearrangement f t} ∩ Ioi 0 =
      {t : ℝ | c < μ.decreasingRearrangement f t} ∩ Ioc 0 1 := by
    ext t
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioc]
    refine ⟨fun ⟨hc, ht0⟩ ↦ ⟨hc, ht0, ?_⟩, fun ⟨hc, ht0, _⟩ ↦ ⟨hc, ht0⟩⟩
    by_contra hgt
    push Not at hgt
    have hle0 : μ.decreasingRearrangement f t ≤ 0 := by
      rw [Measure.decreasingRearrangement_le_iff]
      exact (measure_mono (subset_univ _)).trans
        (by rw [measure_univ]; exact ENNReal.one_le_ofReal.mpr hgt.le)
    exact not_lt_of_ge (hle0.trans (_root_.zero_le (a := c))) hc
  rw [Measure.restrict_apply' measurableSet_Ioc, ← hsub_Iic,
    ← Measure.restrict_apply' measurableSet_Ioi]
  exact μ.volume_restrict_setOf_lt_decreasingRearrangement f c

/-- Integrability of `leftDecreasingRearrangement μ ϕ` on $(0, 1]$ when $\phi$ is integrable. -/
lemma integrableOn_leftDecreasingRearrangement [IsProbabilityMeasure μ]
    {ϕ : X → ℝ} (hmeas : Measurable ϕ) (hint : Integrable ϕ μ) :
    IntegrableOn (leftDecreasingRearrangement μ ϕ) (Ioc 0 1) := by
  have hint_drr : IntegrableOn (decreasingRearrangementReal μ ϕ) (Ioc 0 1) := by
    have h := integrableOn_decreasingRearrangementReal μ hint
    rw [Measure.real, measure_univ, ENNReal.toReal_one] at h
    rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hae := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)
    (leftDecreasingRearrangement_ae_eq_decreasingRearrangementReal (μ := μ) hmeas)
  exact hint_drr.congr (hae.mono fun _ h ↦ h.symm)

/-- Integral identity $\int_0^1 \phi^*(t)\,dt = \int_X \phi\,d\mu$ for nonnegative integrable
measurable $\phi : X \to \mathbb{R}$. -/
theorem integral_leftDecreasingRearrangement_eq [IsProbabilityMeasure μ]
    {ϕ : X → ℝ} (hmeas : Measurable ϕ) (hnonneg : ∀ x, 0 ≤ ϕ x)
    (hint : Integrable ϕ μ) :
    ∫ t in (0 : ℝ)..1, leftDecreasingRearrangement μ ϕ t = ∫ x, ϕ x ∂μ := by
  have heq := equimeasurable_leftDecreasingRearrangement (μ := μ) hmeas
  have hlint : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (leftDecreasingRearrangement μ ϕ t) =
      ∫⁻ x, ENNReal.ofReal (ϕ x) ∂μ := by
    have h1 := heq.lintegral_eq
      (ENNReal.measurable_ofReal.comp (measurable_leftDecreasingRearrangement hmeas)).aemeasurable
      (ENNReal.measurable_ofReal.comp hmeas.norm).aemeasurable
    simpa only [Real.norm_eq_abs, fun x ↦ abs_of_nonneg (hnonneg x)] using h1
  have hint_lhs : IntegrableOn (leftDecreasingRearrangement μ ϕ) (Ioc 0 1) :=
    integrableOn_leftDecreasingRearrangement hmeas hint
  have h1 := ofReal_integral_eq_lintegral_ofReal hint_lhs
    (Eventually.of_forall fun t ↦ leftDecreasingRearrangement_nonneg μ ϕ t)
  have h2 := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnonneg)
  rw [integral_of_le zero_le_one]
  rw [hlint, ← h2] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun t ↦ leftDecreasingRearrangement_nonneg μ ϕ t)
    (integral_nonneg hnonneg)).mp h1

/-- Right-hand limit at $0$: $\lim_{t \to 0^+} \phi^*(t) = \|\phi\|_{L^\infty(\mu)}$. -/
theorem tendsto_leftDecreasingRearrangement_nhdsGT_zero [IsProbabilityMeasure μ]
    {ϕ : X → ℝ} (_hmeas : Measurable ϕ) (hbdd : eLpNormEssSup ϕ μ < ⊤) :
    Tendsto (leftDecreasingRearrangement μ ϕ) (𝓝[>] 0) (𝓝 (eLpNormEssSup ϕ μ).toReal) := by
  set M := (eLpNormEssSup ϕ μ).toReal
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · exact eventually_nhdsWithin_of_forall fun t _ ↦
        ha0.trans_le (leftDecreasingRearrangement_nonneg μ ϕ t)
    · have ha_lt : ENNReal.ofReal a < eLpNormEssSup ϕ μ :=
        (ENNReal.ofReal_lt_iff_lt_toReal ha0 hbdd.ne).mpr ha
      have hpos_m : 0 < μ {x | a < |ϕ x|} := by
        by_contra h0
        push Not at h0
        have hzero : μ {x | a < |ϕ x|} = 0 := nonpos_iff_eq_zero.mp h0
        have hae_le : ∀ᵐ x ∂μ, ‖ϕ x‖ₑ ≤ ENNReal.ofReal a := by
          rw [ae_iff]
          have hsub : {x | ¬ ‖ϕ x‖ₑ ≤ ENNReal.ofReal a} ⊆ {x | a < |ϕ x|} := by
            intro x hx
            simp only [not_le, mem_ofPred_eq, Real.eNorm_eq_ofReal_abs] at hx ⊢
            exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha0).mp hx
          exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans hzero.le)
        exact not_lt_of_ge (essSup_le_of_ae_le _ hae_le) ha_lt
      have hfin_m : μ {x | a < |ϕ x|} ≠ ⊤ := measure_ne_top μ _
      set δ := (μ {x | a < |ϕ x|}).toReal
      have hδ0 : 0 < δ := ENNReal.toReal_pos hpos_m.ne' hfin_m
      refine mem_nhdsWithin.mpr ⟨Ioo (-1) δ, isOpen_Ioo, ⟨by linarith, hδ0⟩, fun t ht ↦ ?_⟩
      have ht0 : 0 < t := ht.2
      have ht_lt_δ : ENNReal.ofReal t < μ {x | a < |ϕ x|} :=
        (ENNReal.ofReal_lt_iff_lt_toReal ht0.le hfin_m).mpr ht.1.2
      have ha_le : a ≤ leftDecreasingRearrangement μ ϕ t := by
        refine le_csInf ?_ fun y hy ↦ ?_
        · set z₀ := M + 1
          refine ⟨z₀, by positivity, ?_⟩
          rw [measure_setOf_abs_gt_eq_zero_of_gt_eLpNormEssSup hbdd (by dsimp [z₀]; linarith)]
          exact ENNReal.ofReal_pos.mpr ht0
        · by_contra hlt_a
          push Not at hlt_a
          have hmono : μ {x | a < |ϕ x|} ≤ μ {x | y < |ϕ x|} :=
            measure_mono fun _ hx ↦ lt_trans hlt_a hx
          exact not_lt_of_ge hmono (hy.2.trans ht_lt_δ)
      rcases eq_or_lt_of_le ha_le with _ha_eq | hstrict
      · exfalso
        have hinner : {x | a < |ϕ x|} = ⋃ n : ℕ, {x | a + 1 / ((n : ℝ) + 1) < |ϕ x|} := by
          ext x
          simp only [mem_ofPred_eq, mem_iUnion]
          refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
          · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
            exact ⟨n, by linarith⟩
          · exact lt_trans (by linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity]) hn
        have hlim_n : Tendsto (fun n : ℕ ↦ μ {x | a + 1 / ((n : ℝ) + 1) < |ϕ x|})
            atTop (𝓝 (μ {x | a < |ϕ x|})) := by
          rw [hinner]
          refine tendsto_measure_iUnion_atTop fun m n hmn x hx ↦ ?_
          simp only [mem_ofPred_eq] at hx ⊢
          have hle_div : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
          linarith
        obtain ⟨N, hN⟩ := ((tendsto_order.1 hlim_n).1 (ENNReal.ofReal t) ht_lt_δ).exists
        have hpos_N : 0 < 1 / ((N : ℝ) + 1) := by positivity
        have hN_le : a + 1 / ((N : ℝ) + 1) ≤ leftDecreasingRearrangement μ ϕ t := by
          refine le_csInf ?_ fun y hy ↦ ?_
          · refine ⟨M + 1, by positivity, ?_⟩
            rw [measure_setOf_abs_gt_eq_zero_of_gt_eLpNormEssSup hbdd (by linarith)]
            exact ENNReal.ofReal_pos.mpr ht0
          · by_contra hlt_y
            push Not at hlt_y
            have hmono : μ {x | a + 1 / ((N : ℝ) + 1) < |ϕ x|} ≤ μ {x | y < |ϕ x|} :=
              measure_mono fun _ hx ↦ lt_trans hlt_y hx
            exact not_lt_of_ge hmono (hy.2.trans hN)
        linarith
      · exact hstrict
  · refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_
    exact (leftDecreasingRearrangement_le_eLpNormEssSup hbdd ht).trans_lt hb

/-- Value at $t = 1$: $\phi^*(1) = \mathrm{ess\,inf}_X \phi$ for nonnegative bounded
measurable $\phi$. -/
theorem leftDecreasingRearrangement_one [IsProbabilityMeasure μ]
    {ϕ : X → ℝ} (hmeas : Measurable ϕ) (hnonneg : ∀ x, 0 ≤ ϕ x)
    (hbdd : eLpNormEssSup ϕ μ < ⊤) :
    leftDecreasingRearrangement μ ϕ 1 =
      (essInf (fun x ↦ ENNReal.ofReal (ϕ x)) μ).toReal := by
  set f : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (ϕ x)
  have hf_le_top : essInf f μ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hae := ae_essInf_le (f := f) (μ := μ)
    rw [htop] at hae
    obtain ⟨x, hx⟩ := hae.exists
    simp [f] at hx
  set m := (essInf f μ).toReal
  have hrew_abs : ∀ y : ℝ, {x | y < |ϕ x|} = {x | y < ϕ x} := fun y ↦ by
    ext x; simp [abs_of_nonneg (hnonneg x)]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hy0 : 0 < m + ε := by linarith [ENNReal.toReal_nonneg (a := essInf f μ)]
    refine leftDecreasingRearrangement_le_of_measure_lt hy0 ?_
    rw [ENNReal.ofReal_one, hrew_abs]
    have hlt_inf : essInf f μ < ENNReal.ofReal (m + ε) :=
      (ENNReal.lt_ofReal_iff_toReal_lt hf_le_top.ne).mpr (by linarith)
    have hpos_le : 0 < μ {x | ϕ x ≤ m + ε} := by
      by_contra h0
      push Not at h0
      have hzero : μ {x | ϕ x ≤ m + ε} = 0 := nonpos_iff_eq_zero.mp h0
      have hae_gt : ∀ᵐ x ∂μ, ENNReal.ofReal (m + ε) ≤ f x := by
        rw [ae_iff]
        have hsub : {x | ¬ ENNReal.ofReal (m + ε) ≤ f x} ⊆ {x | ϕ x ≤ m + ε} := by
          intro x hx
          simp only [not_le, mem_ofPred_eq, f] at hx ⊢
          exact le_of_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hnonneg x)).mp hx)
        exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans hzero.le)
      exact not_lt_of_ge (le_essInf_of_ae_le (ENNReal.ofReal (m + ε)) hae_gt) hlt_inf
    have hcompl : {x | m + ε < ϕ x} = {x | ϕ x ≤ m + ε}ᶜ := by
      ext x; simp [not_le]
    rw [hcompl, prob_compl_eq_one_sub (measurableSet_le hmeas measurable_const)]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos_le.ne'
  · refine le_csInf ?_ fun y hy ↦ ?_
    · set z₀ := (eLpNormEssSup ϕ μ).toReal + 1
      refine ⟨z₀, by positivity, ?_⟩
      rw [measure_setOf_abs_gt_eq_zero_of_gt_eLpNormEssSup hbdd (by dsimp [z₀]; linarith)]
      exact ENNReal.ofReal_pos.mpr zero_lt_one
    · by_contra hlt_m
      push Not at hlt_m
      obtain ⟨y', hy_lt_y', hy'_lt_m⟩ := exists_between hlt_m
      have hy'_pos : 0 < y' := lt_trans hy.1 hy_lt_y'
      have hy'_lt_inf : ENNReal.ofReal y' < essInf f μ :=
        (ENNReal.ofReal_lt_iff_lt_toReal hy'_pos.le hf_le_top.ne).mpr hy'_lt_m
      have hae_ge : ∀ᵐ x ∂μ, ENNReal.ofReal y' ≤ f x :=
        (ae_essInf_le (f := f) (μ := μ)).mono fun _ hx ↦ hy'_lt_inf.le.trans hx
      have hzero_le : μ {x | ϕ x ≤ y} = 0 := by
        rw [ae_iff] at hae_ge
        have hsub : {x | ϕ x ≤ y} ⊆ {x | ¬ ENNReal.ofReal y' ≤ f x} := by
          intro x hx
          simp only [not_le, mem_ofPred_eq, f]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hnonneg x)).mpr
            (lt_of_le_of_lt (show ϕ x ≤ y from hx) hy_lt_y')
        exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans hae_ge.le)
      have hcompl : {x | y < ϕ x} = {x | ϕ x ≤ y}ᶜ := by ext x; simp [not_le]
      have hmeas_one : μ {x | y < |ϕ x|} = 1 := by
        rw [hrew_abs, hcompl, prob_compl_eq_one_sub (measurableSet_le hmeas measurable_const),
          hzero_le, tsub_zero]
      have hy2 := hy.2
      rw [hmeas_one, ENNReal.ofReal_one] at hy2
      exact lt_irrefl 1 hy2

end LeftRearrangement

section NikolidakisMaximalBound

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Running average $s \mapsto \frac{1}{s}\int_0^s g(u)\,du$ of a nonnegative antitone function on
$(0, 1]$ (extended by $0$ on $(1, \infty)$) is antitone on $(0, \infty)$. -/
lemma antitoneOn_runningAvg_indicator_Ioc {g : ℝ → ℝ}
    (hnonneg : ∀ u ∈ Ioc (0 : ℝ) 1, 0 ≤ g u)
    (hanti : AntitoneOn g (Ioc (0 : ℝ) 1))
    (hint : IntegrableOn g (Ioc (0 : ℝ) 1)) :
    AntitoneOn (fun s : ℝ ↦ s⁻¹ * ∫ u in (0 : ℝ)..s, (Ioc (0 : ℝ) 1).indicator g u) (Ioi 0) := by
  set g₁ : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator g
  have hg₁_int : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable g₁ volume 0 s := by
    intro s hs
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
    exact (hint.integrable_indicator measurableSet_Ioc).integrableOn
  have hg₁_nn : ∀ u : ℝ, 0 ≤ g₁ u := fun u ↦ by
    by_cases hu : u ∈ Ioc (0 : ℝ) 1
    · simp [g₁, indicator_of_mem hu, hnonneg u hu]
    · simp [g₁, indicator_of_notMem hu]
  have hg₁_anti : AntitoneOn g₁ (Ioi 0) := by
    intro u hu v hv huv
    by_cases hv1 : v ≤ 1
    · have hu1 : u ≤ 1 := huv.trans hv1
      simp only [g₁, indicator_of_mem (show u ∈ Ioc 0 1 from ⟨hu, hu1⟩),
        indicator_of_mem (show v ∈ Ioc 0 1 from ⟨hv, hv1⟩)]
      exact hanti ⟨hu, hu1⟩ ⟨hv, hv1⟩ huv
    · simp only [g₁, indicator_of_notMem (fun h : v ∈ Ioc 0 1 ↦ hv1 h.2)]
      exact hg₁_nn u
  intro t ht s _ hts
  dsimp only
  rw [div_eq_inv_mul _ s |>.symm, div_eq_inv_mul _ t |>.symm]
  have hs : 0 < s := lt_of_lt_of_le ht hts
  rw [div_le_div_iff₀ hs ht]
  have hts_mem : t ∈ uIcc (0 : ℝ) s := by rw [uIcc_of_le hs.le]; exact ⟨ht.le, hts⟩
  rw [← integral_add_adjacent_intervals
    ((hg₁_int s hs.le).mono_set (uIcc_subset_uIcc_left hts_mem))
    ((hg₁_int s hs.le).mono_set (uIcc_subset_uIcc_right hts_mem))]
  have hleft : t * g₁ t ≤ ∫ u in (0 : ℝ)..t, g₁ u := by
    rw [intervalIntegral.integral_of_le ht.le]
    have h1 : ∫ _ in Ioc (0 : ℝ) t, g₁ t ≤ ∫ u in Ioc (0 : ℝ) t, g₁ u :=
      setIntegral_mono_on (integrableOn_const (by simp))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp (hg₁_int t ht.le))
        measurableSet_Ioc fun u hu ↦ hg₁_anti hu.1 ht hu.2
    simpa only [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal ht.le, smul_eq_mul] using h1
  have hright : ∫ u in t..s, g₁ u ≤ (s - t) * g₁ t := by
    have h1 : ∫ u in t..s, g₁ u ≤ ∫ _ in t..s, g₁ t := by
      refine integral_mono_on hts ((hg₁_int s hs.le).mono_set (uIcc_subset_uIcc_right hts_mem))
        intervalIntegrable_const fun u hu ↦ ?_
      exact hg₁_anti ht (lt_of_lt_of_le ht hu.1) hu.1
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h1
  have hdiff_nn : 0 ≤ s - t := sub_nonneg.mpr hts
  have hprod : (∫ u in t..s, g₁ u) * t ≤ (∫ u in (0 : ℝ)..t, g₁ u) * (s - t) :=
    calc (∫ u in t..s, g₁ u) * t
        ≤ ((s - t) * g₁ t) * t := mul_le_mul_of_nonneg_right hright ht.le
      _ = (t * g₁ t) * (s - t) := by ring
      _ ≤ (∫ u in (0 : ℝ)..t, g₁ u) * (s - t) := mul_le_mul_of_nonneg_right hleft hdiff_nn
  linarith [show (∫ u in (0 : ℝ)..t, g₁ u) * s =
    (∫ u in (0 : ℝ)..t, g₁ u) * t + (∫ u in (0 : ℝ)..t, g₁ u) * (s - t) by ring,
    show ((∫ u in (0 : ℝ)..t, g₁ u) + ∫ u in t..s, g₁ u) * t =
    (∫ u in (0 : ℝ)..t, g₁ u) * t + (∫ u in t..s, g₁ u) * t by ring]

private lemma weak_type_one_one_dyadicTreeMaximal [IsProbabilityMeasure μ] [IsAtomless μ]
    (T : MeasurableTree μ) {ϕ : X → ℝ} (hmeas : Measurable ϕ) (lam : ℝ) :
    ENNReal.ofReal lam * μ {x : X | ENNReal.ofReal lam < dyadicTreeMaximal T ϕ x} ≤
      ∫⁻ x in {x : X | ENNReal.ofReal lam < dyadicTreeMaximal T ϕ x}, ‖ϕ x‖ₑ ∂μ := by
  set E' := {x : X | ENNReal.ofReal lam < dyadicTreeMaximal T ϕ x}
  set 𝒞 : Set (Set X) :=
    {I ∈ T.sets | ENNReal.ofReal lam < (μ I)⁻¹ * ∫⁻ x in I, ‖ϕ x‖ₑ ∂μ}
  have hE'_sUnion : E' = ⋃₀ (T.minimalAncestors 𝒞) := by
    rw [T.sUnion_minimalAncestors (𝒞 := 𝒞) (fun _ hI ↦ hI.1)]
    ext x
    simp only [E', mem_ofPred_eq, dyadicTreeMaximal_def, mem_sUnion, 𝒞]
    constructor
    · intro hx
      obtain ⟨I, hI⟩ := lt_iSup_iff.mp hx
      obtain ⟨hIsets, hI⟩ := lt_iSup_iff.mp hI
      obtain ⟨hxI, havg⟩ := lt_iSup_iff.mp hI
      exact ⟨I, ⟨hIsets, havg⟩, hxI⟩
    · rintro ⟨I, ⟨hIsets, havg⟩, hxI⟩
      exact lt_iSup_iff.mpr ⟨I, lt_iSup_iff.mpr ⟨hIsets, lt_iSup_iff.mpr ⟨hxI, havg⟩⟩⟩
  have hmin_sub : T.minimalAncestors 𝒞 ⊆ T.sets := fun _ hI ↦ hI.1.1
  have hmin_disj := T.minimalAncestors_pairwise_aeDisjoint 𝒞
  rw [hE'_sUnion, T.measure_sUnion_eq_tsum hmin_sub hmin_disj,
    T.setLIntegral_sUnion_eq_tsum hmin_sub hmin_disj hmeas.eNorm, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun I ↦ ?_
  have hI_mem : I.1 ∈ 𝒞 := I.2.1
  have hI_sets : I.1 ∈ T.sets := hI_mem.1
  have havg : ENNReal.ofReal lam < (μ I.1)⁻¹ * ∫⁻ x in I.1, ‖ϕ x‖ₑ ∂μ := hI_mem.2
  have hmul := mul_le_mul_of_nonneg_left havg.le (zero_le (a := μ I.1))
  rwa [← mul_assoc,
    ENNReal.mul_inv_cancel (T.pos_measure I.1 hI_sets).ne' MeasurableTree.measure_ne_top,
    one_mul, mul_comm] at hmul

/-- When $\phi \in L^1(\mu)$, the maximal function $\mathcal{M}_{\mathcal{T}}\phi$ is
$\mu$-almost everywhere finite. -/
theorem ae_dyadicTreeMaximal_lt_top [IsProbabilityMeasure μ] [IsAtomless μ]
    (T : MeasurableTree μ) {ϕ : X → ℝ} (hmeas : Measurable ϕ) (hint : Integrable ϕ μ) :
    ∀ᵐ x ∂μ, dyadicTreeMaximal T ϕ x < ⊤ := by
  set S := {x : X | ¬ dyadicTreeMaximal T ϕ x < ⊤}
  rw [ae_iff]
  by_contra hne
  have hpos : 0 < (μ S).toReal := ENNReal.toReal_pos hne (measure_ne_top μ S)
  set L := ∫⁻ x, ‖ϕ x‖ₑ ∂μ
  have hL_lt : L < ⊤ := hint.hasFiniteIntegral
  obtain ⟨n, hn⟩ := exists_nat_gt (L.toReal / (μ S).toReal)
  set En := {x : X | ENNReal.ofReal ((n : ℝ) + 1) < dyadicTreeMaximal T ϕ x}
  have hS_sub : S ⊆ En := fun x hx ↦ by
    have htop : dyadicTreeMaximal T ϕ x = ⊤ := top_le_iff.mp (not_lt.mp hx)
    simp only [En, mem_ofPred_eq, htop, ENNReal.ofReal_lt_top]
  have hweak := weak_type_one_one_dyadicTreeMaximal T hmeas ((n : ℝ) + 1)
  have hle_L : ENNReal.ofReal ((n : ℝ) + 1) * μ S ≤ L :=
    calc ENNReal.ofReal ((n : ℝ) + 1) * μ S
        ≤ ENNReal.ofReal ((n : ℝ) + 1) * μ En :=
          mul_le_mul_of_nonneg_left (measure_mono hS_sub) zero_le
      _ ≤ ∫⁻ x in En, ‖ϕ x‖ₑ ∂μ := hweak
      _ ≤ L := setLIntegral_le_lintegral _ _
  have htoReal := (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ S)) hL_lt.ne).mpr hle_L
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal
  have hdiv := (div_lt_iff₀ hpos).mp hn
  linarith

/-- Nikolidakis's maximal rearrangement inequality (Section 2 Lemma, lines 267–270 of
`arXiv:2104.03585v2`): for every integrable measurable $\phi : X \to [0, \infty)$ and every
$t \in (0, 1]$,
$$(\mathcal{M}_{\mathcal{T}}\phi)^*(t) \le \frac{1}{t}\int_0^t \phi^*(u)\,du.$$ -/
theorem leftDecreasingRearrangement_dyadicTreeMaximal_le [IsProbabilityMeasure μ] [IsAtomless μ]
    (T : MeasurableTree μ) {ϕ : X → ℝ} (hmeas : Measurable ϕ) (_hnonneg : ∀ x, 0 ≤ ϕ x)
    (hint : Integrable ϕ μ) {t : ℝ} (ht0 : 0 < t) (_ht1 : t ≤ 1) :
    leftDecreasingRearrangement μ (dyadicTreeMaximalReal T ϕ) t ≤
      t⁻¹ * ∫ u in (0 : ℝ)..t, leftDecreasingRearrangement μ ϕ u := by
  set A := t⁻¹ * ∫ u in (0 : ℝ)..t, leftDecreasingRearrangement μ ϕ u
  have hϕstar_nn : ∀ u, 0 ≤ leftDecreasingRearrangement μ ϕ u :=
    leftDecreasingRearrangement_nonneg μ ϕ
  have hA_nn : 0 ≤ A :=
    mul_nonneg (inv_nonneg.mpr ht0.le)
      (intervalIntegral.integral_nonneg ht0.le fun u _ ↦ hϕstar_nn u)
  have hϕstar_intOn : IntegrableOn (leftDecreasingRearrangement μ ϕ) (Ioc 0 1) :=
    integrableOn_leftDecreasingRearrangement hmeas hint
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set lam := A + ε
  have hlam0 : 0 < lam := by linarith
  refine leftDecreasingRearrangement_le_of_measure_lt hlam0 ?_
  set E := {x : X | lam < |dyadicTreeMaximalReal T ϕ x|}
  set E' := {x : X | ENNReal.ofReal lam < dyadicTreeMaximal T ϕ x}
  have hE_sub : E ⊆ E' := by
    intro x hx
    simp only [E, mem_ofPred_eq, dyadicTreeMaximalReal_def,
      abs_of_nonneg ENNReal.toReal_nonneg] at hx
    by_cases htop : dyadicTreeMaximal T ϕ x = ⊤
    · simp only [E', mem_ofPred_eq, htop, ENNReal.ofReal_lt_top]
    · exact (ENNReal.ofReal_lt_iff_lt_toReal hlam0.le htop).mpr hx
  have hE'_meas : MeasurableSet E' :=
    measurableSet_lt measurable_const (measurable_dyadicTreeMaximal T ϕ)
  have hweak : ENNReal.ofReal lam * μ E' ≤ ∫⁻ x in E', ‖ϕ x‖ₑ ∂μ :=
    weak_type_one_one_dyadicTreeMaximal T hmeas lam
  by_contra hnot_lt
  push Not at hnot_lt
  have hμE'_ge : ENNReal.ofReal t ≤ μ E' := hnot_lt.trans (measure_mono hE_sub)
  have hμE'_ne_top : μ E' ≠ ⊤ := measure_ne_top μ E'
  set s := (μ E').toReal
  have hs_ge_t : t ≤ s := (ENNReal.ofReal_le_iff_le_toReal hμE'_ne_top).mp hμE'_ge
  have hs0 : 0 < s := lt_of_lt_of_le ht0 hs_ge_t
  have hs1 : s ≤ 1 := by
    have hle1 : μ E' ≤ 1 :=
      calc μ E' ≤ μ univ := measure_mono (subset_univ E')
        _ = 1 := measure_univ
    exact (ENNReal.toReal_le_toReal hμE'_ne_top ENNReal.one_ne_top).mpr hle1
  have hHL : ∫⁻ x in E', ‖ϕ x‖ₑ ∂μ ≤
      ENNReal.ofReal (∫ u in (0 : ℝ)..s, leftDecreasingRearrangement μ ϕ u) := by
    have h1 : ∫⁻ x in E', ‖ϕ x‖ₑ ∂μ = ∫⁻ x, ‖ϕ x‖ₑ * E'.indicator 1 x ∂μ := by
      rw [← lintegral_indicator hE'_meas]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ E' <;> simp [hx]
    rw [h1]
    have hhl := lintegral_mul_le_lintegral_decreasingRearrangement_mul (μ := μ)
      (g := E'.indicator 1) hmeas.eNorm.aemeasurable
      (measurable_const.indicator hE'_meas).aemeasurable
    have hind_rearr : ∀ u : ℝ,
        μ.decreasingRearrangement (E'.indicator 1) u =
          if ENNReal.ofReal u < μ E' then 1 else 0 := fun u ↦
      μ.decreasingRearrangement_indicator E' 1 u
    have hprod_eq : ∫⁻ u in Ioi (0 : ℝ),
        μ.decreasingRearrangement (‖ϕ ·‖ₑ) u * μ.decreasingRearrangement (E'.indicator 1) u =
        ∫⁻ u in Ioc (0 : ℝ) s, ENNReal.ofReal (leftDecreasingRearrangement μ ϕ u) := by
      have hae_ioo_ioc : Ioo (0 : ℝ) s =ᵐ[volume] Ioc (0 : ℝ) s := Ioo_ae_eq_Ioc
      have hset : ∫⁻ u in Ioi (0 : ℝ),
          μ.decreasingRearrangement (‖ϕ ·‖ₑ) u * μ.decreasingRearrangement (E'.indicator 1) u =
          ∫⁻ u in Ioo (0 : ℝ) s, μ.decreasingRearrangement (‖ϕ ·‖ₑ) u := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : u ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hu, hind_rearr u]
          by_cases hus : u < s
          · have hu_lt : ENNReal.ofReal u < μ E' :=
              (ENNReal.ofReal_lt_iff_lt_toReal hu.le hμE'_ne_top).mpr hus
            simp [hu_lt, indicator_of_mem (show u ∈ Ioo 0 s from ⟨hu, hus⟩)]
          · have hu_ge : μ E' ≤ ENNReal.ofReal u := by
              rw [← ENNReal.ofReal_toReal hμE'_ne_top]
              exact ENNReal.ofReal_le_ofReal (not_lt.mp hus)
            simp [not_lt_of_ge hu_ge, indicator_of_notMem (fun h : u ∈ Ioo 0 s ↦ hus h.2)]
        · rw [indicator_of_notMem hu,
            indicator_of_notMem (fun h : u ∈ Ioo 0 s ↦ hu h.1)]
      rw [hset, setLIntegral_congr hae_ioo_ioc]
      have hae := leftDecreasingRearrangement_ae_eq_decreasingRearrangementReal (μ := μ) hmeas
      have hae_s := ae_restrict_of_ae_restrict_of_subset
        (show Ioc (0 : ℝ) s ⊆ Ioi (0 : ℝ) from Ioc_subset_Ioi_self) hae
      have hae_s' : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) s),
          leftDecreasingRearrangement μ ϕ u = decreasingRearrangementReal μ ϕ u ∧ 0 < u :=
        hae_s.and (ae_restrict_mem measurableSet_Ioc |>.mono fun _ h ↦ h.1)
      refine lintegral_congr_ae (hae_s'.mono fun u ⟨hu, hu0⟩ ↦ ?_)
      have hrew_enorm : (‖ϕ ·‖ₑ) = (fun x ↦ ENNReal.ofReal |ϕ x|) := by
        ext x; exact Real.eNorm_eq_ofReal_abs (ϕ x)
      dsimp only
      rw [hrew_enorm, hu, decreasingRearrangementReal_def,
        ENNReal.ofReal_toReal
          (decreasingRearrangement_ofReal_abs_lt_top μ hmeas.aemeasurable hu0).ne]
    have hint_s : IntegrableOn (leftDecreasingRearrangement μ ϕ) (Ioc 0 s) :=
      hϕstar_intOn.mono_set (Ioc_subset_Ioc_right hs1)
    have hboch := ofReal_integral_eq_lintegral_ofReal hint_s
      (Eventually.of_forall fun u ↦ hϕstar_nn u)
    rw [integral_of_le hs0.le, hboch, ← hprod_eq]
    exact hhl
  have havg_mono := antitoneOn_runningAvg_indicator_Ioc
    (fun u _ ↦ hϕstar_nn u)
    ((leftDecreasingRearrangement_antitoneOn hmeas).mono Ioc_subset_Ioi_self)
    hϕstar_intOn
  have havg_le : s⁻¹ * ∫ u in (0 : ℝ)..s, leftDecreasingRearrangement μ ϕ u ≤ A := by
    have hcomp := havg_mono ht0 hs0 hs_ge_t
    dsimp only at hcomp
    have hcongr_t :
        ∫ u in (0 : ℝ)..t, (Ioc (0 : ℝ) 1).indicator (leftDecreasingRearrangement μ ϕ) u =
        ∫ u in (0 : ℝ)..t, leftDecreasingRearrangement μ ϕ u := by
      rw [integral_of_le ht0.le, integral_of_le ht0.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
        indicator_of_mem (⟨hu.1, hu.2.trans _ht1⟩ : u ∈ Ioc 0 1) _
    have hcongr_s :
        ∫ u in (0 : ℝ)..s, (Ioc (0 : ℝ) 1).indicator (leftDecreasingRearrangement μ ϕ) u =
        ∫ u in (0 : ℝ)..s, leftDecreasingRearrangement μ ϕ u := by
      rw [integral_of_le hs0.le, integral_of_le hs0.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
        indicator_of_mem (⟨hu.1, hu.2.trans hs1⟩ : u ∈ Ioc 0 1) _
    rwa [hcongr_t, hcongr_s] at hcomp
  have hchain : ENNReal.ofReal (lam * s) ≤ ENNReal.ofReal (A * s) := by
    have h1 : ENNReal.ofReal lam * μ E' ≤ ENNReal.ofReal (A * s) := by
      calc ENNReal.ofReal lam * μ E' ≤ ∫⁻ x in E', ‖ϕ x‖ₑ ∂μ := hweak
        _ ≤ ENNReal.ofReal (∫ u in (0 : ℝ)..s, leftDecreasingRearrangement μ ϕ u) := hHL
        _ = ENNReal.ofReal (s * (s⁻¹ * ∫ u in (0 : ℝ)..s, leftDecreasingRearrangement μ ϕ u)) := by
            congr 1; field_simp [hs0.ne']
        _ ≤ ENNReal.ofReal (s * A) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left havg_le hs0.le)
        _ = ENNReal.ofReal (A * s) := by ring_nf
    rw [ENNReal.ofReal_mul hlam0.le, ENNReal.ofReal_toReal hμE'_ne_top]
    exact h1
  have hreal_le : lam * s ≤ A * s :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA_nn hs0.le)).mp hchain
  nlinarith

end NikolidakisMaximalBound

section SymmetrizationUpperBound

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- If $\phi^*$ is bounded above on $(0, 1]$ by $M$,
then $\|\phi\|_{L^\infty(\mu)} \le \max(M, 0)$. -/
theorem eLpNormEssSup_le_of_leftDecreasingRearrangement_le [IsProbabilityMeasure μ]
    {ϕ : X → ℝ} (hmeas : Measurable ϕ) {M : ℝ}
    (hbdd : ∀ t ∈ Ioc (0 : ℝ) 1, leftDecreasingRearrangement μ ϕ t ≤ M) :
    eLpNormEssSup ϕ μ ≤ ENNReal.ofReal (max M 0) := by
  let M₀ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  refine essSup_le_of_ae_le _ ?_
  change ∀ᵐ x ∂μ, ‖ϕ x‖ₑ ≤ ENNReal.ofReal M₀
  rw [ae_iff]
  have hsub : {x | ¬ ‖ϕ x‖ₑ ≤ ENNReal.ofReal M₀} ⊆
      ⋃ n : ℕ, {x | M₀ + 1 / ((n : ℝ) + 1) < |ϕ x|} := by
    intro x hx
    simp only [not_le, mem_ofPred_eq, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hM₀_nn] at hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    exact mem_iUnion.mpr ⟨n, by simp only [mem_ofPred_eq]; linarith⟩
  refine nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  rw [zero_add]
  rcases eq_or_ne ε (⊤ : ℝ≥0∞) with hε_top | hε_top
  · rw [hε_top]; exact le_top
  have hε0 : 0 < min (ε.toReal / 2) 1 :=
    lt_min (half_pos (ENNReal.toReal_pos hε.ne' hε_top)) zero_lt_one
  let t := min (ε.toReal / 2) 1
  have ht_mem : t ∈ Ioc (0 : ℝ) 1 := ⟨hε0, min_le_right _ _⟩
  have hunion_le : μ (⋃ n : ℕ, {x | M₀ + 1 / ((n : ℝ) + 1) < |ϕ x|}) ≤ ENNReal.ofReal t := by
    have hmono : Monotone (fun n : ℕ ↦ {x | M₀ + 1 / ((n : ℝ) + 1) < |ϕ x|}) := by
      intro m n hmn x hx
      simp only [mem_ofPred_eq] at hx ⊢
      have hle_div : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    rw [hmono.measure_iUnion]
    refine iSup_le fun n ↦ ?_
    have hlt_y : leftDecreasingRearrangement μ ϕ t < M₀ + 1 / ((n : ℝ) + 1) := by
      calc leftDecreasingRearrangement μ ϕ t ≤ M := hbdd t ht_mem
        _ ≤ M₀ := le_max_left M 0
        _ < M₀ + 1 / ((n : ℝ) + 1) := by linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity]
    rw [leftDecreasingRearrangement_def,
      csInf_lt_iff ⟨0, fun z hz ↦ (mem_ofPred_eq.mp hz).1.le⟩
        (leftDecreasingRearrangement_set_nonempty hmeas ht_mem.1)] at hlt_y
    obtain ⟨y', hy'mem, hy'lt⟩ := hlt_y
    exact (measure_mono fun _ hx ↦ lt_trans hy'lt hx).trans hy'mem.2.le
  refine hunion_le.trans ?_
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact le_top
  · rw [← ENNReal.ofReal_toReal hε_top]
    exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (half_le_self ENNReal.toReal_nonneg))

/-- Extended-real monotone lifting of a real function $G$ on $[0, \infty)$:
`monotoneENNReal G r = ⨆ y ≥ 0, ⨆ (_ : ENNReal.ofReal y ≤ r), ENNReal.ofReal (G y)`. -/
@[expose] noncomputable def monotoneENNReal (G : ℝ → ℝ) (r : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (y : ℝ) (_ : 0 ≤ y) (_ : ENNReal.ofReal y ≤ r), ENNReal.ofReal (G y)

theorem monotoneENNReal_ofReal {G : ℝ → ℝ} (hG_mono : MonotoneOn G (Ici 0))
    {x : ℝ} (hx : 0 ≤ x) :
    monotoneENNReal G (ENNReal.ofReal x) = ENNReal.ofReal (G x) := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun y hy ↦ iSup_le fun hyx ↦ ?_
    have hy_le : y ≤ x := (ENNReal.ofReal_le_ofReal_iff hx).mp hyx
    exact ENNReal.ofReal_le_ofReal (hG_mono hy hx hy_le)
  · exact le_iSup₂_of_le x hx (le_iSup_of_le le_rfl le_rfl)

theorem monotoneENNReal_mono (G : ℝ → ℝ) : Monotone (monotoneENNReal G) := by
  intro r₁ r₂ hle
  refine iSup₂_le fun y hy ↦ iSup_le fun hyr₁ ↦ ?_
  exact le_iSup₂_of_le y hy (le_iSup_of_le (hyr₁.trans hle) le_rfl)

@[fun_prop]
theorem measurable_monotoneENNReal (G : ℝ → ℝ) : Measurable (monotoneENNReal G) :=
  (monotoneENNReal_mono G).measurable

theorem monotoneENNReal_top (G : ℝ → ℝ) :
    monotoneENNReal G ⊤ = ⨆ (y : ℝ) (_ : 0 ≤ y), ENNReal.ofReal (G y) := by
  simp [monotoneENNReal]

private lemma integrable_of_leftDecreasingRearrangement_eqOn [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} {ϕ : X → ℝ} (hϕ_meas : Measurable ϕ)
    (hϕ_rearr : EqOn (leftDecreasingRearrangement μ ϕ) g (Ioc 0 1))
    (hg_int : ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (g u) < ⊤) :
    Integrable ϕ μ := by
  have heq := equimeasurable_leftDecreasingRearrangement (μ := μ) hϕ_meas
  have hmeas_abs : Measurable (fun x ↦ |ϕ x|) := by
    simpa only [Real.norm_eq_abs] using hϕ_meas.norm
  have hlint := heq.lintegral_eq
    (ENNReal.measurable_ofReal.comp
      (measurable_leftDecreasingRearrangement (μ := μ) hϕ_meas)).aemeasurable
    (ENNReal.measurable_ofReal.comp hmeas_abs).aemeasurable
  have hcongr : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (leftDecreasingRearrangement μ ϕ t) =
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (g t) :=
    setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ congrArg ENNReal.ofReal (hϕ_rearr ht)
  have hfin : ∫⁻ x, ‖ϕ x‖ₑ ∂μ < ⊤ := by
    have hnorm : (fun x ↦ ENNReal.ofReal |ϕ x|) = (fun x ↦ ‖ϕ x‖ₑ) := by
      ext x; exact (Real.eNorm_eq_ofReal_abs (ϕ x)).symm
    rw [← hnorm, ← hlint, hcongr]
    exact hg_int
  exact ⟨hϕ_meas.aestronglyMeasurable, hfin⟩

private lemma measure_setOf_abs_gt_le_of_leftDecreasingRearrangement_le [IsProbabilityMeasure μ]
    {ψ : X → ℝ} (hψm : Measurable ψ) {t A : ℝ} (ht0 : 0 < t)
    (hrearr : leftDecreasingRearrangement μ ψ t ≤ A) :
    μ {x | A < |ψ x|} ≤ ENNReal.ofReal t := by
  have hsub_u : {x | A < |ψ x|} ⊆ ⋃ n : ℕ, {x | A + 1 / ((n : ℝ) + 1) < |ψ x|} := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    exact mem_iUnion.mpr ⟨n, by simp only [mem_ofPred_eq]; linarith⟩
  have hmono : Monotone (fun n : ℕ ↦ {x | A + 1 / ((n : ℝ) + 1) < |ψ x|}) := by
    intro m n hmn x hx
    simp only [mem_ofPred_eq] at hx ⊢
    have hle_div : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  refine (measure_mono hsub_u).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  have hlt_y : leftDecreasingRearrangement μ ψ t < A + 1 / ((n : ℝ) + 1) :=
    lt_of_le_of_lt hrearr (by linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity])
  rw [leftDecreasingRearrangement_def,
    csInf_lt_iff ⟨0, fun z hz ↦ (mem_ofPred_eq.mp hz).1.le⟩
      (leftDecreasingRearrangement_set_nonempty (μ := μ) hψm ht0)] at hlt_y
  obtain ⟨y', hy'mem, hy'lt⟩ := hlt_y
  exact (measure_mono fun _ hx ↦ lt_trans hy'lt hx).trans hy'mem.2.le

private lemma lintegral_Ioc_eq_top_of_Ioc_one {g : ℝ → ℝ}
    (hg_anti : AntitoneOn g (Ioc (0 : ℝ) 1))
    (hg_int : ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (g u) = ⊤)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (g u) = ⊤ := by
  have hdisj : Disjoint (Ioc (0 : ℝ) t) (Ioc t 1) := by
    rw [disjoint_iff_forall_ne]
    intro u hu v hv huv
    linarith [hu.2, hv.1, huv]
  have hsplit : ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (g u) =
      (∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (g u)) +
        ∫⁻ u in Ioc t 1, ENNReal.ofReal (g u) := by
    rw [← Ioc_union_Ioc_eq_Ioc ht.1.le ht.2,
      Measure.restrict_union hdisj measurableSet_Ioc, lintegral_add_measure]
  have htail_lt : ∫⁻ u in Ioc t 1, ENNReal.ofReal (g u) < ⊤ := by
    have hle : ∫⁻ u in Ioc t 1, ENNReal.ofReal (g u) ≤
        ∫⁻ _ in Ioc t 1, ENNReal.ofReal (g t) := by
      refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
      exact ENNReal.ofReal_le_ofReal (hg_anti ht ⟨ht.1.trans hu.1, hu.2⟩ hu.1.le)
    refine hle.trans_lt ?_
    rw [setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [hg_int] at hsplit
  exact (ENNReal.add_eq_top.mp hsplit.symm).resolve_right htail_lt.ne

private lemma monotoneENNReal_runningAvg_ofReal_eq {g G₁ : ℝ → ℝ}
    (hg_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t)
    (hg_int : IntegrableOn g (Ioc 0 1))
    (hG₁_mono : MonotoneOn G₁ (Ici 0))
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    monotoneENNReal G₁ ((ENNReal.ofReal t)⁻¹ *
        ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (g u)) =
      ENNReal.ofReal (G₁ (t⁻¹ * ∫ u in (0 : ℝ)..t, g u)) := by
  have hg_t_int : IntegrableOn g (Ioc 0 t) := hg_int.mono_set (Ioc_subset_Ioc_right ht.2)
  have hg_t_nn : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) t), 0 ≤ g u :=
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hg_nn u ⟨hu.1, hu.2.trans ht.2⟩
  have hboch := ofReal_integral_eq_lintegral_ofReal hg_t_int hg_t_nn
  have hAg_nn : 0 ≤ t⁻¹ * ∫ u in (0 : ℝ)..t, g u := by
    refine mul_nonneg (inv_nonneg.mpr ht.1.le) ?_
    rw [integral_of_le ht.1.le]
    exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hg_nn u ⟨hu.1, hu.2.trans ht.2⟩
  rw [← hboch, ← intervalIntegral.integral_of_le ht.1.le, ← ENNReal.ofReal_inv_of_pos ht.1,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.1.le), monotoneENNReal_ofReal hG₁_mono hAg_nn]

/-- Unconditional extended-real upper bound in the Nikolidakis–Melas symmetrization principle
(Theorem `\ref{T3}`, lines 274–281 of `arXiv:2104.03585v2`): for every measurable
$\phi : X \to [0, \infty)$ with $\phi^* = g$ on $(0, 1]$ and every measurable $K \subseteq X$ with
$\mu(K) = k \in (0, 1]$,
$$\int_K (G_1 \circ \mathcal{M}_{\mathcal{T}}\phi)(G_2 \circ \phi)\,d\mu \le
  \int_0^k G_1\!\left(\frac{1}{t}\int_0^t g(u)\,du\right) G_2(g(t))\,dt$$
in $\mathbb{R}_{\ge 0}\infty$ without boundedness or integrability assumptions. -/
theorem symmetrization_principle_le [IsProbabilityMeasure μ] [IsAtomless μ]
    (T : MeasurableTree μ) {g : ℝ → ℝ}
    (hg_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t)
    (hg_anti : AntitoneOn g (Ioc (0 : ℝ) 1))
    {G₁ G₂ : ℝ → ℝ}
    (hG₁_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ G₁ x) (hG₁_mono : MonotoneOn G₁ (Ici 0))
    (hG₂_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ G₂ x) (hG₂_mono : MonotoneOn G₂ (Ici 0))
    {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    {ϕ : X → ℝ} (hϕ_meas : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x)
    (hϕ_rearr : EqOn (leftDecreasingRearrangement μ ϕ) g (Ioc 0 1))
    {K : Set X} (hK_meas : MeasurableSet K) (hK_vol : μ K = ENNReal.ofReal k) :
    ∫⁻ x in K, monotoneENNReal G₁ (dyadicTreeMaximal T ϕ x) *
        ENNReal.ofReal (G₂ (ϕ x)) ∂μ ≤
      ∫⁻ t in Ioc (0 : ℝ) k,
        monotoneENNReal G₁ ((ENNReal.ofReal t)⁻¹ *
          ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (g u)) *
        ENNReal.ofReal (G₂ (g t)) := by
  have hk_mem : k ∈ Ioc (0 : ℝ) 1 := ⟨hk0, hk1⟩
  let H₂ : ℝ → ℝ := fun t ↦ G₂ (g t)
  have hH₂_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ H₂ t := fun t ht ↦ hG₂_nn _ (hg_nn t ht)
  have hH₂_anti : AntitoneOn H₂ (Ioc 0 1) := fun s hs t ht hst ↦
    hG₂_mono (hg_nn t ht) (hg_nn s hs) (hg_anti hs ht hst)
  have hH₂_meas : AEMeasurable H₂ (volume.restrict (Ioc 0 1)) := by
    have hsub : Antitone (fun x : Ioc (0 : ℝ) 1 ↦ H₂ x) := fun a b hab ↦ hH₂_anti a.2 b.2 hab
    have hmeas_ext :
        Measurable (Function.extend (Subtype.val : Ioc (0 : ℝ) 1 → ℝ)
          (fun x : Ioc (0 : ℝ) 1 ↦ H₂ x) (fun _ ↦ (0 : ℝ))) :=
      (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurable_extend
        hsub.measurable measurable_const
    exact (hmeas_ext.aemeasurable.aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        Subtype.val_injective.extend_apply _ _ ⟨t, ht⟩)).aemeasurable
  have hG₁_mono_sub : Monotone (fun y : Ici (0 : ℝ) ↦ G₁ y) :=
    fun a b hab ↦ hG₁_mono a.2 b.2 hab
  have hG₂_mono_sub : Monotone (fun y : Ici (0 : ℝ) ↦ G₂ y) :=
    fun a b hab ↦ hG₂_mono a.2 b.2 hab
  have hϕ_sub_meas : Measurable (fun x ↦ (⟨ϕ x, mem_Ici.mpr (hϕ_nn x)⟩ : Ici (0 : ℝ))) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurable_comp_iff.mp hϕ_meas
  have hG₂ϕ_meas : Measurable (fun x ↦ G₂ (ϕ x)) := hG₂_mono_sub.measurable.comp hϕ_sub_meas
  let F₂ : X → ℝ≥0∞ := K.indicator (fun x ↦ ENNReal.ofReal (G₂ (ϕ x)))
  have hF₂_meas : Measurable F₂ := (ENNReal.measurable_ofReal.comp hG₂ϕ_meas).indicator hK_meas
  have hF₂_rearr_le :
      ∀ t ∈ Ioc (0 : ℝ) k, μ.decreasingRearrangement F₂ t ≤ ENNReal.ofReal (H₂ t) := by
    intro t ht
    have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hk_mem.2⟩
    rw [Measure.decreasingRearrangement_le_iff]
    have hsub : {x | ENNReal.ofReal (H₂ t) < F₂ x} ⊆ {x | g t < |ϕ x|} := by
      intro x hx
      simp only [F₂, mem_ofPred_eq] at hx
      by_cases hxK : x ∈ K
      · simp only [indicator_of_mem hxK,
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hH₂_nn t ht1)] at hx
        simp only [mem_ofPred_eq, abs_of_nonneg (hϕ_nn x)]
        by_contra hle
        push Not at hle
        exact not_lt_of_ge (hG₂_mono (hϕ_nn x) (hg_nn t ht1) hle) hx
      · simp [indicator_of_notMem hxK] at hx
    exact (measure_mono hsub).trans
      (measure_setOf_abs_gt_le_of_leftDecreasingRearrangement_le hϕ_meas ht.1 (hϕ_rearr ht1).le)
  have hF₂_rearr_zero : ∀ t : ℝ, k < t → μ.decreasingRearrangement F₂ t = 0 := by
    intro t hkt
    rw [← nonpos_iff_eq_zero, Measure.decreasingRearrangement_le_iff]
    have hsub : {x | (0 : ℝ≥0∞) < F₂ x} ⊆ K := by
      intro x hx
      by_contra hxK
      simp [F₂, indicator_of_notMem hxK] at hx
    exact (measure_mono hsub).trans (by rw [hK_vol]; exact ENNReal.ofReal_le_ofReal hkt.le)
  by_cases hg_int : ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (g u) = ⊤
  · have hlhs_le : ∫⁻ x in K, monotoneENNReal G₁ (dyadicTreeMaximal T ϕ x) *
        ENNReal.ofReal (G₂ (ϕ x)) ∂μ ≤ monotoneENNReal G₁ ⊤ * ∫⁻ x, F₂ x ∂μ := by
      have h1 : ∫⁻ x in K, monotoneENNReal G₁ (dyadicTreeMaximal T ϕ x) *
          ENNReal.ofReal (G₂ (ϕ x)) ∂μ =
          ∫⁻ x, monotoneENNReal G₁ (dyadicTreeMaximal T ϕ x) * F₂ x ∂μ := by
        rw [← lintegral_indicator hK_meas]
        refine lintegral_congr fun x ↦ ?_
        by_cases hxK : x ∈ K
        · simp [F₂, indicator_of_mem hxK]
        · simp [F₂, indicator_of_notMem hxK]
      rw [h1, ← lintegral_const_mul _ hF₂_meas]
      exact lintegral_mono fun x ↦
        mul_le_mul_of_nonneg_right (monotoneENNReal_mono G₁ le_top) zero_le
    have hF₂_int_le : ∫⁻ x, F₂ x ∂μ ≤ ∫⁻ t in Ioc (0 : ℝ) k, ENNReal.ofReal (H₂ t) := by
      rw [← μ.lintegral_decreasingRearrangement hF₂_meas.aemeasurable,
        ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_mono fun t ↦ ?_
      by_cases ht : 0 < t
      · rw [indicator_of_mem ht]
        by_cases htk : t ≤ k
        · rw [indicator_of_mem (⟨ht, htk⟩ : t ∈ Ioc (0 : ℝ) k)]
          exact hF₂_rearr_le t ⟨ht, htk⟩
        · rw [hF₂_rearr_zero t (not_le.mp htk),
            indicator_of_notMem (fun h : t ∈ Ioc 0 k ↦ htk h.2)]
      · rw [indicator_of_notMem ht, indicator_of_notMem (fun h : t ∈ Ioc 0 k ↦ ht h.1)]
    have hH₂_enn_meas :
        AEMeasurable (fun t ↦ ENNReal.ofReal (H₂ t)) (volume.restrict (Ioc 0 k)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (hH₂_meas.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hk1) le_rfl))
    have hrhs_eq : monotoneENNReal G₁ ⊤ * ∫⁻ t in Ioc (0 : ℝ) k, ENNReal.ofReal (H₂ t) =
        ∫⁻ t in Ioc (0 : ℝ) k,
          monotoneENNReal G₁ ((ENNReal.ofReal t)⁻¹ *
            ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (g u)) *
          ENNReal.ofReal (G₂ (g t)) := by
      rw [← lintegral_const_mul'' _ hH₂_enn_meas]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hk1⟩
      rw [lintegral_Ioc_eq_top_of_Ioc_one hg_anti hg_int ht1,
        ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)]
    exact hlhs_le.trans (mul_le_mul_of_nonneg_left hF₂_int_le zero_le |>.trans_eq hrhs_eq)
  · have hg_int_lt : ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (g u) < ⊤ :=
      lt_top_iff_ne_top.mpr hg_int
    have hϕ_int : Integrable ϕ μ :=
      integrable_of_leftDecreasingRearrangement_eqOn hϕ_meas hϕ_rearr hg_int_lt
    have hg_intOn : IntegrableOn g (Ioc 0 1) :=
      (integrableOn_leftDecreasingRearrangement hϕ_meas hϕ_int).congr
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hϕ_rearr ht)
    let H₁ : ℝ → ℝ := fun t ↦ G₁ (t⁻¹ * ∫ u in (0 : ℝ)..t, g u)
    have hAg_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ t⁻¹ * ∫ u in (0 : ℝ)..t, g u := by
      intro t ht
      refine mul_nonneg (inv_nonneg.mpr ht.1.le) ?_
      rw [integral_of_le ht.1.le]
      exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hg_nn u ⟨hu.1, hu.2.trans ht.2⟩
    have hH₁_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ H₁ t := fun t ht ↦ hG₁_nn _ (hAg_nn t ht)
    let M_op : X → ℝ := dyadicTreeMaximalReal T ϕ
    have hM_meas : Measurable M_op := measurable_dyadicTreeMaximalReal T ϕ
    have hM_nn : ∀ x, 0 ≤ M_op x := fun _ ↦ ENNReal.toReal_nonneg
    have hM_sub_meas : Measurable (fun x ↦ (⟨M_op x, mem_Ici.mpr (hM_nn x)⟩ : Ici (0 : ℝ))) :=
      (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurable_comp_iff.mp hM_meas
    have hG₁M_meas : Measurable (fun x ↦ G₁ (M_op x)) := hG₁_mono_sub.measurable.comp hM_sub_meas
    let F₁ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (G₁ (M_op x))
    have hF₁_meas : Measurable F₁ := ENNReal.measurable_ofReal.comp hG₁M_meas
    have hhl := lintegral_mul_le_lintegral_decreasingRearrangement_mul (μ := μ)
      hF₁_meas.aemeasurable hF₂_meas.aemeasurable
    have hF₁_rearr : ∀ t ∈ Ioc (0 : ℝ) 1, μ.decreasingRearrangement F₁ t ≤
      ENNReal.ofReal (H₁ t) := by
      intro t ht
      rw [Measure.decreasingRearrangement_le_iff]
      have hAg_t : t⁻¹ * ∫ u in (0 : ℝ)..t, g u =
          t⁻¹ * ∫ u in (0 : ℝ)..t, leftDecreasingRearrangement μ ϕ u := by
        congr 1
        rw [integral_of_le ht.1.le, integral_of_le ht.1.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
          (hϕ_rearr ⟨hu.1, hu.2.trans ht.2⟩).symm
      have hM_rearr_le : leftDecreasingRearrangement μ M_op t ≤ t⁻¹ * ∫ u in (0 : ℝ)..t, g u := by
        rw [hAg_t]
        exact leftDecreasingRearrangement_dyadicTreeMaximal_le T hϕ_meas hϕ_nn hϕ_int ht.1 ht.2
      have hsub :
          {x | ENNReal.ofReal (H₁ t) < F₁ x} ⊆ {x | t⁻¹ * ∫ u in (0 : ℝ)..t, g u < |M_op x|} := by
        intro x hx
        simp only [F₁, mem_ofPred_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hH₁_nn t ht)] at hx
        simp only [mem_ofPred_eq, abs_of_nonneg (hM_nn x)]
        by_contra hle
        push Not at hle
        exact not_lt_of_ge (hG₁_mono (hM_nn x) (hAg_nn t ht) hle) hx
      exact (measure_mono hsub).trans
        (measure_setOf_abs_gt_le_of_leftDecreasingRearrangement_le hM_meas ht.1 hM_rearr_le)
    have hrhs_lint : ∫⁻ t in Ioi (0 : ℝ),
        μ.decreasingRearrangement F₁ t * μ.decreasingRearrangement F₂ t ≤
        ∫⁻ t in Ioc (0 : ℝ) k, ENNReal.ofReal (H₁ t) * ENNReal.ofReal (H₂ t) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_mono fun t ↦ ?_
      by_cases ht : 0 < t
      · rw [indicator_of_mem ht]
        by_cases htk : t ≤ k
        · have ht_mem : t ∈ Ioc (0 : ℝ) k := ⟨ht, htk⟩
          have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, htk.trans hk1⟩
          rw [indicator_of_mem ht_mem]
          exact mul_le_mul' (hF₁_rearr t ht1) (hF₂_rearr_le t ht_mem)
        · rw [hF₂_rearr_zero t (not_le.mp htk), mul_zero,
            indicator_of_notMem (fun h : t ∈ Ioc 0 k ↦ htk h.2)]
      · rw [indicator_of_notMem ht,
          indicator_of_notMem (fun h : t ∈ Ioc 0 k ↦ ht h.1)]
    have hlhs_ae : ∫⁻ x in K, monotoneENNReal G₁ (dyadicTreeMaximal T ϕ x) *
        ENNReal.ofReal (G₂ (ϕ x)) ∂μ = ∫⁻ x, F₁ x * F₂ x ∂μ := by
      have hM_lt := ae_dyadicTreeMaximal_lt_top T hϕ_meas hϕ_int
      have h1 : ∫⁻ x in K, monotoneENNReal G₁ (dyadicTreeMaximal T ϕ x) *
          ENNReal.ofReal (G₂ (ϕ x)) ∂μ =
          ∫⁻ x, monotoneENNReal G₁ (dyadicTreeMaximal T ϕ x) * F₂ x ∂μ := by
        rw [← lintegral_indicator hK_meas]
        refine lintegral_congr fun x ↦ ?_
        by_cases hxK : x ∈ K
        · simp [F₂, indicator_of_mem hxK]
        · simp [F₂, indicator_of_notMem hxK]
      rw [h1]
      refine lintegral_congr_ae (hM_lt.mono fun x hx ↦ ?_)
      have hx_eq : dyadicTreeMaximal T ϕ x = ENNReal.ofReal (M_op x) :=
        (ENNReal.ofReal_toReal hx.ne).symm
      dsimp only [F₁]
      rw [hx_eq, monotoneENNReal_ofReal hG₁_mono (hM_nn x)]
    have hrhs_eq : ∫⁻ t in Ioc (0 : ℝ) k, ENNReal.ofReal (H₁ t) * ENNReal.ofReal (H₂ t) =
        ∫⁻ t in Ioc (0 : ℝ) k,
          monotoneENNReal G₁ ((ENNReal.ofReal t)⁻¹ *
            ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (g u)) *
          ENNReal.ofReal (G₂ (g t)) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [monotoneENNReal_runningAvg_ofReal_eq hg_nn hg_intOn hG₁_mono ⟨ht.1, ht.2.trans hk1⟩]
    rw [hlhs_ae, ← hrhs_eq]
    exact hhl.trans hrhs_lint

/-- Bochner-integral upper bound in the Nikolidakis–Melas symmetrization principle
(Theorem `\ref{T3}`, lines 274–281 of `arXiv:2104.03585v2`) for integrable $g$ and integrable
right-hand side, deduced from `symmetrization_principle_le`. -/
theorem symmetrization_principle_real_le [IsProbabilityMeasure μ] [IsAtomless μ]
    (T : MeasurableTree μ) {g : ℝ → ℝ}
    (hg_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t)
    (hg_anti : AntitoneOn g (Ioc (0 : ℝ) 1))
    (hg_int : IntegrableOn g (Ioc 0 1))
    {G₁ G₂ : ℝ → ℝ}
    (hG₁_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ G₁ x) (hG₁_mono : MonotoneOn G₁ (Ici 0))
    (hG₂_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ G₂ x) (hG₂_mono : MonotoneOn G₂ (Ici 0))
    {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1)
    {ϕ : X → ℝ} (hϕ_meas : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x)
    (hϕ_rearr : EqOn (leftDecreasingRearrangement μ ϕ) g (Ioc 0 1))
    {K : Set X} (hK_meas : MeasurableSet K) (hK_vol : μ K = ENNReal.ofReal k)
    (hrhs_int : IntegrableOn
      (fun t ↦ G₁ (t⁻¹ * ∫ u in (0 : ℝ)..t, g u) * G₂ (g t)) (Ioc 0 k)) :
    ∫ x in K, G₁ (dyadicTreeMaximalReal T ϕ x) * G₂ (ϕ x) ∂μ ≤
      ∫ t in (0 : ℝ)..k, G₁ (t⁻¹ * ∫ u in (0 : ℝ)..t, g u) * G₂ (g t) := by
  have hg_lint_nn : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ g u :=
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hg_nn u hu
  have hg_lint_lt : ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (g u) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_lint_nn]
    exact ENNReal.ofReal_lt_top
  have hϕ_int : Integrable ϕ μ :=
    integrable_of_leftDecreasingRearrangement_eqOn hϕ_meas hϕ_rearr hg_lint_lt
  have hM_lt := ae_dyadicTreeMaximal_lt_top T hϕ_meas hϕ_int
  have hAg_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ t⁻¹ * ∫ u in (0 : ℝ)..t, g u := by
    intro t ht
    refine mul_nonneg (inv_nonneg.mpr ht.1.le) ?_
    rw [integral_of_le ht.1.le]
    exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦ hg_nn u ⟨hu.1, hu.2.trans ht.2⟩
  let lhsFn : X → ℝ := fun x ↦ G₁ (dyadicTreeMaximalReal T ϕ x) * G₂ (ϕ x)
  let rhsFn : ℝ → ℝ := fun t ↦ G₁ (t⁻¹ * ∫ u in (0 : ℝ)..t, g u) * G₂ (g t)
  have hlhs_nn : ∀ x, 0 ≤ lhsFn x := fun x ↦
    mul_nonneg (hG₁_nn _ ENNReal.toReal_nonneg) (hG₂_nn _ (hϕ_nn x))
  have hlhs_meas : Measurable lhsFn := by
    have hG₁_sub : Monotone (fun y : Ici (0 : ℝ) ↦ G₁ y) := fun a b hab ↦ hG₁_mono a.2 b.2 hab
    have hG₂_sub : Monotone (fun y : Ici (0 : ℝ) ↦ G₂ y) := fun a b hab ↦ hG₂_mono a.2 b.2 hab
    have hM_sub : Measurable
        (fun x ↦ (⟨dyadicTreeMaximalReal T ϕ x,
          mem_Ici.mpr ENNReal.toReal_nonneg⟩ : Ici (0 : ℝ))) :=
      (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurable_comp_iff.mp
        (measurable_dyadicTreeMaximalReal T ϕ)
    have hϕ_sub : Measurable (fun x ↦ (⟨ϕ x, mem_Ici.mpr (hϕ_nn x)⟩ : Ici (0 : ℝ))) :=
      (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurable_comp_iff.mp hϕ_meas
    exact (hG₁_sub.measurable.comp hM_sub).mul (hG₂_sub.measurable.comp hϕ_sub)
  have hlhs_eq : ∫⁻ x in K, ENNReal.ofReal (lhsFn x) ∂μ =
      ∫⁻ x in K, monotoneENNReal G₁ (dyadicTreeMaximal T ϕ x) *
        ENNReal.ofReal (G₂ (ϕ x)) ∂μ := by
    refine lintegral_congr_ae (ae_restrict_of_ae (hM_lt.mono fun x hx ↦ ?_))
    have hx_eq : dyadicTreeMaximal T ϕ x = ENNReal.ofReal (dyadicTreeMaximalReal T ϕ x) :=
      (ENNReal.ofReal_toReal hx.ne).symm
    dsimp only [lhsFn]
    rw [ENNReal.ofReal_mul (hG₁_nn _ (dyadicTreeMaximalReal_nonneg T ϕ x)), hx_eq,
      monotoneENNReal_ofReal hG₁_mono (dyadicTreeMaximalReal_nonneg T ϕ x)]
  have hrhs_eq : ∫⁻ t in Ioc (0 : ℝ) k,
      monotoneENNReal G₁ ((ENNReal.ofReal t)⁻¹ *
        ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (g u)) *
      ENNReal.ofReal (G₂ (g t)) = ∫⁻ t in Ioc (0 : ℝ) k, ENNReal.ofReal (rhsFn t) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hk1⟩
    dsimp only [rhsFn]
    rw [monotoneENNReal_runningAvg_ofReal_eq hg_nn hg_int hG₁_mono ht1,
      ENNReal.ofReal_mul (hG₁_nn _ (hAg_nn t ht1))]
  have hle_enn := symmetrization_principle_le T hg_nn hg_anti hG₁_nn hG₁_mono hG₂_nn hG₂_mono
    hk0 hk1 hϕ_meas hϕ_nn hϕ_rearr hK_meas hK_vol
  have hlhs_lint_le : ∫⁻ x in K, ENNReal.ofReal (lhsFn x) ∂μ ≤
      ∫⁻ t in Ioc (0 : ℝ) k, ENNReal.ofReal (rhsFn t) := by
    rw [hlhs_eq, ← hrhs_eq]
    exact hle_enn
  have hrhs_nn : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) k), 0 ≤ rhsFn t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      mul_nonneg (hG₁_nn _ (hAg_nn t ⟨ht.1, ht.2.trans hk1⟩))
        (hG₂_nn _ (hg_nn t ⟨ht.1, ht.2.trans hk1⟩))
  have hrhs_boch := ofReal_integral_eq_lintegral_ofReal hrhs_int hrhs_nn
  have hlhs_fin : HasFiniteIntegral lhsFn (μ.restrict K) := by
    change ∫⁻ x in K, ‖lhsFn x‖ₑ ∂μ < ⊤
    simp_rw [Real.eNorm_of_nonneg (hlhs_nn _)]
    exact hlhs_lint_le.trans_lt (hrhs_boch ▸ ENNReal.ofReal_lt_top)
  have hlhs_int : IntegrableOn lhsFn K μ := ⟨hlhs_meas.aestronglyMeasurable, hlhs_fin⟩
  have hlhs_boch := ofReal_integral_eq_lintegral_ofReal hlhs_int (Eventually.of_forall hlhs_nn)
  have hchain : ENNReal.ofReal (∫ x in K, lhsFn x ∂μ) ≤
      ENNReal.ofReal (∫ t in Ioc (0 : ℝ) k, rhsFn t) := by
    rw [hlhs_boch, hrhs_boch]
    exact hlhs_lint_le
  rw [integral_of_le hk0.le]
  exact (ENNReal.ofReal_le_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioc fun t ht ↦
      mul_nonneg (hG₁_nn _ (hAg_nn t ⟨ht.1, ht.2.trans hk1⟩))
        (hG₂_nn _ (hg_nn t ⟨ht.1, ht.2.trans hk1⟩)))).mp hchain

end SymmetrizationUpperBound

end Papers.arxiv_2104_03585
