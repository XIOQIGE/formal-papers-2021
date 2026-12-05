module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. K. Boahen, T. Katsekpor, K.
   Doku-Amponsah, "Large deviations for spatial telecommunication systems: The boolean
   model", arXiv:2108.11820v1, https://arxiv.org/abs/2108.11820. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.Basic
public import PaperLib.Probability.LargeDeviations.Mixture
public import PaperLib.Probability.LargeDeviations.PoissonMeasureEntropy
public import PaperLib.Probability.LargeDeviations.PoissonSanov
public import TauCeti.Probability.LargeDeviations.Contraction
public import Papers.arxiv_2108_11820.Model
public import Papers.arxiv_2108_11820.EmpiricalMarkLDP
public import Papers.arxiv_2108_11820.ConditionalAndJoint
public import Papers.arxiv_2108_11820.ConditionalConnectivityLDP
public import Papers.arxiv_2108_11820.JointTightness

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Joint Large Deviation Principle, 3D Specialization, and Convergence in Probability

This module completes the formalization of Section 2.2 and Section 5 of
A. K. Boahen, T. Katsekpor, and K. Doku-Amponsah,
*Large deviations for spatial telecommunication systems: The boolean model* (`arXiv:2108.11820`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Joint LDP for `(L₁ᵒ, L₂ᵒ)` (`Theorem \label{thm:main}`, `main.tex:397-416`,
   `main.tex:762-766`)**: applying Biggins's mixture theorem
   (`hasLDP_map_compProd_of_isExponentiallyTight` and
   `isGoodRateFunction_mixtureRate_of_isExponentiallyTight`) to the marginal Poisson–Sanov LDP
   (`EmpiricalMarkLDP`), sequential conditional connectivity LDPs (`ConditionalConnectivityLDP`),
   and joint exponential tightness (`JointTightness`) establishes `HasLDP` and goodness of
   `jointSymmRate ν (symmConnRefMeasure ψ)` on general Polish Borel spaces `Z` and `MarkSpace d D`.
2. **Homogeneous 3D specialization (`Corollary \label{cor:main}`, `main.tex:421-440`)**: for
   bounded $D \subseteq \mathbb{R}^3$ of positive Lebesgue volume $\mathrm{Vol}(D)$,
   $\mu_\lambda(dx) = \lambda^3\,dx$, and $Q_\lambda(db_x) = \frac{4}{3}\pi r_x^3 /
   (\lambda^2 \mathrm{Vol}(D))$, `(L₁ᵒ, L₂ᵒ)` obeys the joint LDP with kernel
   $\Psi(b_x, b_y) = \frac{16}{9}\pi^2 r_x^3 r_y^3 \frac{\mathrm{Vol}(b_x -
   b_y)}{\mathrm{Vol}(D)^2}$.
3. **Convergence in probability of average connectivity per device (`main.tex:441`)**: from
   uniqueness of the zero of `jointSymmRate`, the scaled empirical edge count
   $|E|/\lambda = \frac{1}{2}\|L_2^o\|$ converges in probability to
   $\frac{8\pi^2}{9\mathrm{Vol}(D)^2} \iint r_x^3 r_y^3 \mathrm{Vol}(b_x -
   b_y)\,Q(db_x)Q(db_y)\,dx\,dy$.
4. **Source discrepancy disproofs and 3D witness**: formal refutations showing that omitting
   endpoint swap symmetry on $\pi$ or restricting $\|\omega\| = 1$ in Equations `\label{4}`
   (`main.tex:407, 431`) fails `HasLDP`, together with an unconditional 3D witness on
   `Metric.ball 0 10`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Metric ProbabilityTheory Real Set
  TauCeti.Probability Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2108_11820

/-! ### 1. Joint Large Deviation Principle (`Theorem \label{thm:main}`) -/

section JointLDP

private lemma subsingleton_finiteMeasure_of_isEmpty {α : Type*} [MeasurableSpace α]
    [IsEmpty α] : Subsingleton (FiniteMeasure α) :=
  ⟨fun μ ν ↦ FiniteMeasure.eq_of_forall_toMeasure_apply_eq μ ν fun s _ ↦ by
    rw [Set.eq_empty_of_isEmpty s]; simp⟩

private lemma probMeasure_eq_of_subsingleton {α : Type*} [MeasurableSpace α] [Subsingleton α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext s _
  by_cases h : ∃ x : α, x ∈ s
  · obtain ⟨x, hx⟩ := h
    have hs : s = Set.univ := Set.eq_univ_iff_forall.2 fun y ↦ Subsingleton.elim x y ▸ hx
    rw [hs]; simp
  · have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ h ⟨y, hy⟩
    rw [hs]; simp

private lemma tendsto_toNNReal_inv_zero' {ι : Type*} {l : Filter ι} {lam : ι → ℝ}
    (hlam : Tendsto lam l atTop) :
    Tendsto (fun i ↦ Real.toNNReal (lam i)⁻¹) l (𝓝 0) := by
  have h1 := (continuous_real_toNNReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp hlam)
  simpa [Function.comp_def] using h1

private lemma eventually_toNNReal_inv_pos' {ι : Type*} {l : Filter ι} {lam : ι → ℝ}
    (hlam : Tendsto lam l atTop) :
    ∀ᶠ i in l, 0 < Real.toNNReal (lam i)⁻¹ :=
  (hlam.eventually_gt_atTop 0).mono fun _ h ↦ Real.toNNReal_pos.2 (inv_pos.2 h)

private lemma tendstoUniformly_comp {α β γ : Type*} [PseudoMetricSpace β] {l : Filter α}
    {f : α → γ → β} {g : γ → β} (hf : TendstoUniformly f g l) {u : ℕ → α}
    (hu : Tendsto u atTop l) : TendstoUniformly (fun n ↦ f (u n)) g atTop := by
  rw [Metric.tendstoUniformly_iff] at hf ⊢
  exact fun ε hε ↦ hu.eventually (hf ε hε)

private lemma toNNReal_inv_eq_invSpeed {lam : ℕ → ℝ} :
    (fun n ↦ Real.toNNReal (lam n)⁻¹) = invSpeed lam :=
  funext fun n ↦ (invSpeed_def lam n).symm

private lemma clamp01_bdd_of_tendstoUniformly {Z ι : Type*} {l : Filter ι}
    {lam : ι → ℝ} (hlam : Tendsto lam l atTop) {p : ι → Z → Z → ℝ}
    {ψ : Z → Z → ℝ} {B : ℝ} (hψ_bdd : ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B)
    (hp_unif : TendstoUniformly (fun i (q : Z × Z) ↦ lam i * p i q.1 q.2)
      (Function.uncurry ψ) l) :
    ∃ B' : ℝ, ∀ᶠ i in l, ∀ u v, lam i * clamp01 (p i u v) ≤ B' := by
  refine ⟨max B 0 + 1, ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.1 hp_unif 1 zero_lt_one,
    hlam.eventually_gt_atTop 0] with i hi hpos u v
  rcases le_or_gt (p i u v) 0 with hp0 | hp0
  · rw [clamp01_apply, min_eq_right (hp0.trans zero_le_one), max_eq_left hp0, mul_zero]
    linarith [le_max_right B 0]
  · have hclamp : clamp01 (p i u v) ≤ p i u v := by
      rw [clamp01_apply, max_eq_right (le_min zero_le_one hp0.le)]; exact min_le_right 1 _
    have hdist := hi (u, v); rw [Real.dist_eq, abs_sub_comm] at hdist
    have hlt : lam i * p i u v < ψ u v + 1 :=
      lt_add_of_sub_left_lt ((le_abs_self _).trans_lt hdist)
    exact (mul_le_mul_of_nonneg_left hclamp hpos.le).trans
      (by linarith [(hψ_bdd u v).2, le_max_left B 0])

private lemma hasWeakLDP_real_of_nat {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] {P : ℝ → Measure X} {I : X → ℝ≥0∞} (hI : LowerSemicontinuous I)
    (hnat : ∀ u : ℕ → ℝ, Tendsto u atTop atTop →
      HasLDP atTop (invSpeed u) (fun n ↦ P (u n)) I) :
    HasWeakLDP atTop (fun lam : ℝ ↦ Real.toNNReal lam⁻¹) P I := by
  rw [hasWeakLDP_iff]
  refine ⟨hI, fun G hG ↦ ?_, fun K hK ↦ ?_⟩
  · rw [le_liminf_iff]; intro y hy
    by_contra hnot
    have hfreq : ∃ᶠ lam : ℝ in atTop,
        ((Real.toNNReal lam⁻¹ : ℝ) : EReal) * ENNReal.log (P lam G) ≤ y :=
      (not_eventually.mp hnot).mono fun _ h ↦ not_lt.1 h
    have hstep : ∀ n : ℕ, ∃ lam : ℝ, (n : ℝ) + 1 ≤ lam ∧
        ((Real.toNNReal lam⁻¹ : ℝ) : EReal) * ENNReal.log (P lam G) ≤ y := fun n ↦ by
      obtain ⟨lam, h1, h2⟩ := (hfreq.and_eventually (eventually_ge_atTop ((n : ℝ) + 1))).exists
      exact ⟨lam, h2, h1⟩
    choose u hu_ge hu_le using hstep
    have hu_top : Tendsto u atTop atTop :=
      tendsto_atTop_mono hu_ge ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hldp_u := hnat u hu_top
    rw [← toNNReal_inv_eq_invSpeed] at hldp_u
    have hlb := (hasLDP_iff_sInf_image.1 hldp_u).2.1 G hG
    have hle_y : liminf (fun n ↦ ((Real.toNNReal (u n)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P (u n) G)) atTop ≤ y := by
      rw [Filter.liminf_eq]
      refine sSup_le fun b hb ↦ ?_
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (hu_le n)
    exact hy.not_ge (hlb.trans hle_y)
  · rw [limsup_le_iff]; intro y hy
    by_contra hnot
    have hfreq : ∃ᶠ lam : ℝ in atTop,
        y ≤ ((Real.toNNReal lam⁻¹ : ℝ) : EReal) * ENNReal.log (P lam K) :=
      (not_eventually.mp hnot).mono fun _ h ↦ not_lt.1 h
    have hstep : ∀ n : ℕ, ∃ lam : ℝ, (n : ℝ) + 1 ≤ lam ∧
        y ≤ ((Real.toNNReal lam⁻¹ : ℝ) : EReal) * ENNReal.log (P lam K) := fun n ↦ by
      obtain ⟨lam, h1, h2⟩ := (hfreq.and_eventually (eventually_ge_atTop ((n : ℝ) + 1))).exists
      exact ⟨lam, h2, h1⟩
    choose u hu_ge hu_le using hstep
    have hu_top : Tendsto u atTop atTop :=
      tendsto_atTop_mono hu_ge ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hldp_u := hnat u hu_top
    rw [← toNNReal_inv_eq_invSpeed] at hldp_u
    have hub := (hasLDP_iff_sInf_image.1 hldp_u).2.2 K hK.isClosed
    have hy_le : y ≤ limsup (fun n ↦ ((Real.toNNReal (u n)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P (u n) K)) atTop := by
      rw [Filter.limsup_eq]
      refine le_sInf fun b hb ↦ ?_
      obtain ⟨n, hn⟩ := hb.exists
      exact (hu_le n).trans hn
    exact hy.not_ge (hy_le.trans hub)

/-- Identification of `jointSymmRate ν (symmConnRefMeasure ψ)` with the additive
`ProbabilityTheory.mixtureRate` of the marginal KL divergence and the symmetric conditional rate. -/
theorem jointSymmRate_eq_mixtureRate {Z : Type*} [MeasurableSpace Z]
    (ν : FiniteMeasure Z) (ψ : Z → Z → ℝ) :
    jointSymmRate ν (symmConnRefMeasure ψ) =
      ProbabilityTheory.mixtureRate
        (fun ω : FiniteMeasure Z ↦ klDiv (ω : Measure Z) (ν : Measure Z))
        (fun ω pi ↦ conditionalSymmRate (symmConnRefMeasure ψ ω) pi) := by
  ext p; rw [jointSymmRate_apply, ProbabilityTheory.mixtureRate_apply]

section PolishJoint

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- **Joint LDP for `jointBooleanSampleLaw` (`Theorem \label{thm:main}`, `(r, Q)`
parameterization)**: on any Polish Borel space `Z`, given `lam i → ∞`, tight convergence
`lam i⁻¹ • (r i • Q i) → ν`, uniform critical scaling `lam i * p i → ψ` to a continuous
bounded symmetric kernel `ψ`, and joint exponential tightness, `jointBooleanSampleLaw` satisfies
`HasLDP` at speed `Real.toNNReal (lam i)⁻¹` with good rate function
`jointSymmRate ν (symmConnRefMeasure ψ)`. -/
theorem hasLDP_jointBooleanSampleLaw {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {lam : ι → ℝ} (hlam : Tendsto lam l atTop) {r : ι → ℝ≥0} {Q : ι → Measure Z}
    [∀ i, IsProbabilityMeasure (Q i)] {ν : FiniteMeasure Z}
    (hΛ : Tendsto (fun i ↦
      Real.toNNReal (lam i)⁻¹ • (r i • (Q i).toProbabilityMeasure.toFiniteMeasure)) l (𝓝 ν))
    (htight : ∃ S ∈ l, IsTightMeasureSet
      {((Real.toNNReal (lam i)⁻¹ •
        (r i • (Q i).toProbabilityMeasure.toFiniteMeasure) : FiniteMeasure Z) :
        Measure Z) | i ∈ S})
    {p : ι → Z → Z → ℝ} (hp : ∀ i, Measurable (Function.uncurry (p i)))
    {ψ : Z → Z → ℝ} (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) (hψ_symm : ∀ u v, ψ u v = ψ v u)
    (hp_unif : TendstoUniformly (fun i (q : Z × Z) ↦ lam i * p i q.1 q.2)
      (Function.uncurry ψ) l)
    (htight_joint : IsExponentiallyTight l (fun i ↦ Real.toNNReal (lam i)⁻¹)
      (fun i ↦ jointBooleanSampleLaw (lam i) (r i) (Q i) (hp i))) :
    HasLDP l (fun i ↦ Real.toNNReal (lam i)⁻¹)
      (fun i ↦ jointBooleanSampleLaw (lam i) (r i) (Q i) (hp i))
      (jointSymmRate ν (symmConnRefMeasure ψ)) ∧
    IsGoodRateFunction (jointSymmRate ν (symmConnRefMeasure ψ)) := by
  let ε : ι → ℝ≥0 := fun i ↦ Real.toNNReal (lam i)⁻¹
  have hε₀ : Tendsto ε l (𝓝 0) := tendsto_toNNReal_inv_zero' hlam
  have hε_pos : ∀ᶠ i in l, 0 < ε i := eventually_toNNReal_inv_pos' hlam
  let Qcfg : ∀ _ : ι, Measure (ℕ × (ℕ → Z)) :=
    fun i ↦ poissonConfigSampleLaw (r i) (Q i)
  have _ : ∀ i, IsProbabilityMeasure (Qcfg i) :=
    fun i ↦ instIsProbabilityMeasurePoissonConfigSampleLaw (r i) (Q i)
  let πcfg : ∀ _ : ι, ℕ × (ℕ → Z) → FiniteMeasure Z :=
    fun i cfg ↦ empiricalMarkFiniteMeasure (lam i) cfg.1 cfg.2
  let Kcfg : ∀ _ : ι, Kernel (ℕ × (ℕ → Z)) (FiniteMeasure (Z × Z)) :=
    fun i ↦ condConnectivityKernel (lam i) (hp i)
  have hπ_meas : ∀ i, Measurable (πcfg i) := fun i ↦ measurable_empiricalMarkFiniteMeasure (lam i)
  have hmarg : HasLDP l ε (fun i ↦ (Qcfg i).map (πcfg i))
      (fun ω : FiniteMeasure Z ↦ klDiv (ω : Measure Z) (ν : Measure Z)) := by
    dsimp only [Qcfg, πcfg]
    exact hasLDP_map_empiricalMarkFiniteMeasure_poissonConfigSampleLaw hlam hΛ htight
  have hcond : ∀ (ω : FiniteMeasure Z) (u : ℕ → ι) (ωs : ℕ → ℕ × (ℕ → Z)),
      Tendsto u atTop l → Tendsto (fun n ↦ πcfg (u n) (ωs n)) atTop (𝓝 ω) →
        HasLDP atTop (ε ∘ u) (fun n ↦ Kcfg (u n) (ωs n))
          (conditionalSymmRate (symmConnRefMeasure ψ ω)) := by
    intro ω u ωs hu hω
    have hsp : (ε ∘ u) = invSpeed (lam ∘ u) := funext fun n ↦ (invSpeed_def (lam ∘ u) n).symm
    have hK_eq : (fun n ↦ (Kcfg (u n)) (ωs n)) =
        fun n ↦ condConnectivityLaw ((lam ∘ u) n) (p (u n)) (ωs n).1 (ωs n).2 :=
      funext fun n ↦ condConnectivityKernel_apply (lam (u n)) (hp (u n)) (ωs n)
    rw [hsp, hK_eq]
    exact hasLDP_condConnectivityLaw (hlam.comp hu) hψ_cont hψ_bdd hψ_symm
      (tendstoUniformly_comp hp_unif hu) hω
  have hlaw_eq : (fun i ↦ (Qcfg i ⊗ₘ Kcfg i).map (Prod.map (πcfg i) id)) =
      fun i ↦ jointBooleanSampleLaw (lam i) (r i) (Q i) (hp i) :=
    funext fun i ↦ (jointBooleanSampleLaw_def (lam i) (r i) (Q i) (hp i)).symm
  rw [jointSymmRate_eq_mixtureRate]
  refine ⟨?_, ProbabilityTheory.isGoodRateFunction_mixtureRate_of_isExponentiallyTight
    hε₀ hε_pos hπ_meas hmarg hcond (hlaw_eq ▸ htight_joint)⟩
  simpa only [hlaw_eq] using
    ProbabilityTheory.hasLDP_map_compProd_of_isExponentiallyTight hε₀ hε_pos hπ_meas hmarg hcond
      (hlaw_eq ▸ htight_joint)

/-- **Joint LDP for `jointBooleanNetworkLaw` (`Theorem \label{thm:main}`, general filter
version)**: on any Polish Borel space `Z`, under `lam i → ∞`, tight convergence
`lam i⁻¹ • Λ i → ν`, and uniform critical scaling `lam i * p i → ψ` to a continuous bounded
symmetric kernel `ψ`, `(L₁ᵒ, L₂ᵒ)` satisfies `HasLDP` at speed `Real.toNNReal (lam i)⁻¹` with
good rate function `jointSymmRate ν (symmConnRefMeasure ψ)`. -/
theorem hasLDP_jointBooleanNetworkLaw {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {lam : ι → ℝ} (hlam : Tendsto lam l atTop)
    {Λ : ι → FiniteMeasure Z} {ν : FiniteMeasure Z}
    (hΛ : Tendsto (fun i ↦ Real.toNNReal (lam i)⁻¹ • Λ i) l (𝓝 ν))
    (htight : ∃ S ∈ l, IsTightMeasureSet
      {((Real.toNNReal (lam i)⁻¹ • Λ i : FiniteMeasure Z) : Measure Z) | i ∈ S})
    {p : ι → Z → Z → ℝ} (hp : ∀ i, Measurable (Function.uncurry (p i)))
    {ψ : Z → Z → ℝ} (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) (hψ_symm : ∀ u v, ψ u v = ψ v u)
    (hp_unif : TendstoUniformly (fun i (q : Z × Z) ↦ lam i * p i q.1 q.2)
      (Function.uncurry ψ) l) :
    HasLDP l (fun i ↦ Real.toNNReal (lam i)⁻¹)
      (fun i ↦ jointBooleanNetworkLaw (lam i) (Λ i) (hp i))
      (jointSymmRate ν (symmConnRefMeasure ψ)) ∧
    IsGoodRateFunction (jointSymmRate ν (symmConnRefMeasure ψ)) := by
  by_cases hZ : Nonempty Z
  · obtain ⟨z₀⟩ := hZ
    have _ : Nonempty Z := ⟨z₀⟩
    classical
    let r : ι → ℝ≥0 := fun i ↦ (Λ i).mass
    let Q : ι → Measure Z := fun i ↦
      if Λ i = 0 then Measure.dirac z₀ else ((Λ i).normalize : Measure Z)
    have hQ_prob : ∀ i, IsProbabilityMeasure (Q i) := fun i ↦ by
      dsimp only [Q]; split_ifs
      · infer_instance
      · infer_instance
    have hΛ_eq : ∀ i, r i • (Q i).toProbabilityMeasure.toFiniteMeasure = Λ i := fun i ↦ by
      dsimp only [r, Q]; split_ifs with h0
      · simp [h0]
      · exact FiniteMeasure.toMeasure_injective <| by
          simp [FiniteMeasure.toMeasure_smul,
            FiniteMeasure.toMeasure_normalize_eq_of_ne_zero _ h0, smul_smul,
            mul_inv_cancel₀ ((Λ i).mass_ne_zero_iff.2 h0)]
    have hlaw_eq : (fun i ↦ jointBooleanNetworkLaw (lam i) (Λ i) (hp i)) =
        fun i ↦ jointBooleanSampleLaw (lam i) (r i) (Q i) (hp i) := funext fun i ↦ by
      rw [jointBooleanSampleLaw_eq_jointBooleanNetworkLaw, hΛ_eq i]
    have htight_joint := isExponentiallyTight_jointBooleanNetworkLaw_of_tendstoUniformly
      hlam hΛ htight hp hψ_bdd.choose_spec hp_unif
    rw [hlaw_eq] at htight_joint ⊢
    exact hasLDP_jointBooleanSampleLaw hlam (hΛ.congr fun i ↦ by rw [hΛ_eq i])
      ⟨htight.choose, htight.choose_spec.1, by
        simpa [hΛ_eq] using htight.choose_spec.2⟩ hp hψ_cont hψ_bdd hψ_symm hp_unif htight_joint
  · rw [not_nonempty_iff] at hZ
    have _ : Subsingleton (FiniteMeasure Z) := subsingleton_finiteMeasure_of_isEmpty
    have _ : Subsingleton (FiniteMeasure (Z × Z)) := subsingleton_finiteMeasure_of_isEmpty
    have hν0 : ν = 0 := Subsingleton.elim ν 0
    have hrate : jointSymmRate ν (symmConnRefMeasure ψ) =
        Set.indicator ({((0 : FiniteMeasure Z), (0 : FiniteMeasure (Z × Z)))} :
          Set (FiniteMeasure Z × FiniteMeasure (Z × Z)))ᶜ (fun _ ↦ ∞) := by
      ext ⟨ω, pi⟩
      have hω : ω = 0 := Subsingleton.elim ω 0
      have hpi : pi = 0 := Subsingleton.elim pi 0
      have hsym0 : symmConnRefMeasure ψ (0 : FiniteMeasure Z) = 0 := Subsingleton.elim _ 0
      subst hω hpi; rw [hν0]
      simp [jointSymmRate_apply, conditionalSymmRate_of_symm, hsym0]
    have hlaw : (fun i ↦ jointBooleanNetworkLaw (lam i) (Λ i) (hp i)) =
        fun _ ↦ Measure.dirac ((0 : FiniteMeasure Z), (0 : FiniteMeasure (Z × Z))) :=
      funext fun i ↦ probMeasure_eq_of_subsingleton _ _
    rw [hrate, hlaw]
    have hldp := ProbabilityTheory.hasLDP_dirac_of_tendsto (eventually_toNNReal_inv_pos' hlam)
      (tendsto_const_nhds : Tendsto (fun _ : ι ↦
        ((0 : FiniteMeasure Z), (0 : FiniteMeasure (Z × Z)))) l (𝓝 (0, 0)))
    exact ⟨hldp, isGoodRateFunction_of_lowerSemicontinuous hldp.lowerSemicontinuous⟩

/-- **Goodness of `jointSymmRate ν (symmConnRefMeasure ψ)`** on any Polish Borel space `Z`
for any continuous bounded nonnegative symmetric kernel `ψ`. -/
theorem isGoodRateFunction_jointSymmRate (ν : FiniteMeasure Z) {ψ : Z → Z → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) (hψ_symm : ∀ u v, ψ u v = ψ v u) :
    IsGoodRateFunction (jointSymmRate ν (symmConnRefMeasure ψ)) := by
  let lam : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let Λ : ℕ → FiniteMeasure Z := fun n ↦ Real.toNNReal (lam n) • ν
  let p : ℕ → Z → Z → ℝ := fun n u v ↦ (lam n)⁻¹ * ψ u v
  have hlam : Tendsto lam atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hΛ : Tendsto (fun n ↦ Real.toNNReal (lam n)⁻¹ • Λ n) atTop (𝓝 ν) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Eventually.of_forall fun n : ℕ ↦
      (by dsimp only [lam]; positivity : 0 < lam n)] with n hn_pos
    dsimp only [Λ]
    rw [smul_smul, ← Real.toNNReal_mul (inv_nonneg.2 hn_pos.le), inv_mul_cancel₀ hn_pos.ne',
      Real.toNNReal_one, one_smul]
  have htight : ∃ S ∈ (atTop : Filter ℕ), IsTightMeasureSet
      {((Real.toNNReal (lam n)⁻¹ • Λ n : FiniteMeasure Z) : Measure Z) | n ∈ S} := by
    have hKcpt : IsCompact (closure (insert ν (Set.range fun n : ℕ ↦
        Real.toNNReal (lam n)⁻¹ • Λ n))) := by
      rw [hΛ.isCompact_insert_range.isClosed.closure_eq]
      exact hΛ.isCompact_insert_range
    refine ⟨univ, univ_mem,
      (ProbabilityTheory.isTightMeasureSet_of_isCompact_closure_finiteMeasure hKcpt).subset ?_⟩
    rintro _ ⟨n, _, rfl⟩; exact ⟨_, Or.inr ⟨n, rfl⟩, rfl⟩
  have hp : ∀ n, Measurable (Function.uncurry (p n)) := fun n ↦
    measurable_const.mul hψ_cont.measurable
  have hp_unif : TendstoUniformly (fun n (q : Z × Z) ↦ lam n * p n q.1 q.2)
      (Function.uncurry ψ) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    filter_upwards [Eventually.of_forall fun n : ℕ ↦
      (by dsimp only [lam]; positivity : 0 < lam n)] with n hn q
    dsimp only [p]
    rw [mul_inv_cancel_left₀ hn.ne', Function.uncurry_apply_pair, dist_self]
    exact hε
  exact (hasLDP_jointBooleanNetworkLaw hlam hΛ htight hp hψ_cont hψ_bdd hψ_symm hp_unif).2

/-- **Joint LDP for `jointBooleanNetworkLaw` (`Theorem \label{thm:main}`, sequential `ℕ`
version)**: uniform tightness of `lam n⁻¹ • Λ n` holds automatically from weak convergence. -/
theorem hasLDP_jointBooleanNetworkLaw_nat {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop)
    {Λ : ℕ → FiniteMeasure Z} {ν : FiniteMeasure Z}
    (hΛ : Tendsto (fun n ↦ Real.toNNReal (lam n)⁻¹ • Λ n) atTop (𝓝 ν))
    {p : ℕ → Z → Z → ℝ} (hp : ∀ n, Measurable (Function.uncurry (p n)))
    {ψ : Z → Z → ℝ} (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) (hψ_symm : ∀ u v, ψ u v = ψ v u)
    (hp_unif : TendstoUniformly (fun n (q : Z × Z) ↦ lam n * p n q.1 q.2)
      (Function.uncurry ψ) atTop) :
    HasLDP atTop (invSpeed lam) (fun n ↦ jointBooleanNetworkLaw (lam n) (Λ n) (hp n))
      (jointSymmRate ν (symmConnRefMeasure ψ)) := by
  rw [← toNNReal_inv_eq_invSpeed]
  refine (hasLDP_jointBooleanNetworkLaw hlam hΛ ⟨univ, univ_mem, ?_⟩ hp hψ_cont hψ_bdd hψ_symm
    hp_unif).1
  refine (ProbabilityTheory.isTightMeasureSet_of_isCompact_closure_finiteMeasure (by
    rw [hΛ.isCompact_insert_range.isClosed.closure_eq]; exact hΛ.isCompact_insert_range)).subset ?_
  rintro _ ⟨n, _, rfl⟩; exact ⟨_, Or.inr ⟨n, rfl⟩, rfl⟩

/-- **Joint LDP for `jointBooleanNetworkLaw` (`Theorem \label{thm:main}`, continuous `ℝ`
version at speed `invSpeedReal`)**. -/
theorem hasLDP_jointBooleanNetworkLaw_real_of_continuousOn
    {Λ : ℝ → FiniteMeasure Z} {ν : FiniteMeasure Z}
    (hΛ : Tendsto (fun lam : ℝ ↦ invSpeedReal lam • Λ lam) atTop (𝓝 ν))
    {M : ℝ} (hcont : ContinuousOn (fun lam : ℝ ↦ invSpeedReal lam • Λ lam) (Ici M))
    {p : ℝ → Z → Z → ℝ} (hp : ∀ lam : ℝ, Measurable (Function.uncurry (p lam)))
    {ψ : Z → Z → ℝ} (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) (hψ_symm : ∀ u v, ψ u v = ψ v u)
    (hp_unif : TendstoUniformly (fun lam (q : Z × Z) ↦ lam * p lam q.1 q.2)
      (Function.uncurry ψ) atTop) :
    HasLDP atTop invSpeedReal (fun lam : ℝ ↦ jointBooleanNetworkLaw lam (Λ lam) (hp lam))
      (jointSymmRate ν (symmConnRefMeasure ψ)) := by
  have hsp : invSpeedReal = fun lam : ℝ ↦ Real.toNNReal lam⁻¹ :=
    funext fun lam ↦ (toNNReal_inv_eq_invSpeedReal lam).symm
  have htight_joint :=
    isExponentiallyTight_jointBooleanNetworkLaw_real_of_continuousOn hΛ hcont hp
      (clamp01_bdd_of_tendstoUniformly tendsto_id hψ_bdd.choose_spec hp_unif)
  rw [hsp] at hΛ htight_joint ⊢
  refine (hasWeakLDP_real_of_nat
    (isGoodRateFunction_jointSymmRate ν hψ_cont hψ_bdd hψ_symm).lowerSemicontinuous
    fun u hu ↦ hasLDP_jointBooleanNetworkLaw_nat hu (hΛ.comp hu) (fun n ↦ hp (u n))
      hψ_cont hψ_bdd hψ_symm (tendstoUniformly_comp hp_unif hu)).hasLDP_of_isExponentiallyTight
    (tendsto_toNNReal_inv_zero' tendsto_id) htight_joint

end PolishJoint

section MarkSpaceJoint

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}

private lemma tendsto_invSpeedReal_smul_prod' {ι : Type*} {l : Filter ι} {lam : ι → ℝ}
    (hlam : Tendsto lam l atTop) {muLam : ι → FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    {qLam : ι → FiniteMeasure (CoverageBall D)}
    {mu : FiniteMeasure (EuclideanSpace ℝ (Fin d))} {q : FiniteMeasure (CoverageBall D)}
    (hmu : Tendsto (fun i ↦ Real.toNNReal ((lam i) ^ (-3 : ℝ)) • muLam i) l (𝓝 mu))
    (hq : Tendsto (fun i ↦ Real.toNNReal ((lam i) ^ (2 : ℝ)) • qLam i) l (𝓝 q)) :
    Tendsto (fun i ↦ Real.toNNReal (lam i)⁻¹ • ((muLam i).prod (qLam i))) l (𝓝 (mu.prod q)) := by
  have hev : (fun i ↦ Real.toNNReal (lam i)⁻¹ • ((muLam i).prod (qLam i))) =ᶠ[l]
      fun i ↦ (Real.toNNReal ((lam i) ^ (-3 : ℝ)) • muLam i).prod
        (Real.toNNReal ((lam i) ^ (2 : ℝ)) • qLam i) := by
    filter_upwards [hlam.eventually_gt_atTop 0] with i hi
    have hsmul : ∀ (a b : ℝ≥0) (μ : FiniteMeasure (EuclideanSpace ℝ (Fin d)))
        (ν : FiniteMeasure (CoverageBall D)), (a • μ).prod (b • ν) = (a * b) • (μ.prod ν) :=
      fun a b μ ν ↦ FiniteMeasure.toMeasure_injective <| by
        rw [FiniteMeasure.toMeasure_prod, FiniteMeasure.toMeasure_smul,
          FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_prod,
          Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
    rw [hsmul, ← Real.toNNReal_mul (by positivity), ← Real.rpow_add hi,
      show (-3 : ℝ) + 2 = -1 by norm_num, Real.rpow_neg_one]
  exact (continuous_prod.continuousAt.tendsto.comp (hmu.prodMk_nhds hq)).congr'
    (hev.mono fun _ hi ↦ hi.symm)

private lemma markSpaceKernelProps' {ι : Type*} {l : Filter ι} {lam : ι → ℝ}
    (hlam : Tendsto lam l atTop)
    {muLam : ℝ → Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} {qLam : ℝ → CoverageBall D → ℝ≥0∞}
    {mu : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} {q : CoverageBall D → ℝ≥0∞}
    (hmu_symm : ∀ S : Set (EuclideanSpace ℝ (Fin d)), mu (-S) = mu S)
    (hψ_cont : Continuous (fun p : CoverageBall D × CoverageBall D ↦
      asymptoticConnectionKernel mu q p.1 p.2))
    (hmu_unif : TendstoUniformly (fun r (p : CoverageBall D × CoverageBall D) ↦
      r ^ (-3 : ℝ) * (muLam r (p.1.toSet - p.2.toSet)).toReal)
      (fun p ↦ (mu (p.1.toSet - p.2.toSet)).toReal) atTop)
    (hq_unif : TendstoUniformly (fun r (b : CoverageBall D) ↦ r ^ (2 : ℝ) * (qLam r b).toReal)
      (fun b ↦ (q b).toReal) atTop)
    (hmu_bdd : ∃ M : ℝ, ∀ b₁ b₂ : CoverageBall D, (mu (b₁.toSet - b₂.toSet)).toReal ≤ M)
    (hq_bdd : ∃ K : ℝ, ∀ b : CoverageBall D, (q b).toReal ≤ K) :
    let ψ : MarkSpace d D → MarkSpace d D → ℝ := fun x y ↦ asymptoticConnectionKernel mu q x.2 y.2
    Continuous (Function.uncurry ψ) ∧ (∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) ∧
      (∀ u v, ψ u v = ψ v u) ∧
      TendstoUniformly (fun i (q' : MarkSpace d D × MarkSpace d D) ↦
        lam i * connectionProb (muLam (lam i)) (qLam (lam i)) q'.1.2 q'.2.2)
        (Function.uncurry ψ) l := by
  obtain ⟨M, hM⟩ := hmu_bdd; obtain ⟨K, hK⟩ := hq_bdd
  refine ⟨hψ_cont.comp (continuous_snd.prodMap continuous_snd),
    ⟨max M 0 * (max K 0) ^ 2, fun u v ↦ ⟨asymptoticConnectionKernel_nonneg _ _ _ _, by
      dsimp only; rw [asymptoticConnectionKernel_def]
      calc (mu (u.2.toSet - v.2.toSet)).toReal * (q u.2).toReal * (q v.2).toReal
          ≤ max M 0 * max K 0 * max K 0 := mul_le_mul (mul_le_mul ((hM _ _).trans (le_max_left _ _))
            ((hK _).trans (le_max_left _ _)) ENNReal.toReal_nonneg (le_max_right _ _))
            ((hK _).trans (le_max_left _ _)) ENNReal.toReal_nonneg (by positivity)
        _ = max M 0 * (max K 0) ^ 2 := by ring⟩⟩,
    fun u v ↦ by
      dsimp only; rw [asymptoticConnectionKernel_def, asymptoticConnectionKernel_def,
        show v.2.toSet - u.2.toSet = -(u.2.toSet - v.2.toSet) from (neg_sub _ _).symm,
        hmu_symm]; ring,
    ?_⟩
  have hU := (tendstoUniformly_mul_connectionProb hmu_unif hq_unif ⟨M, hM⟩ ⟨K, hK⟩).comp
    (fun p : MarkSpace d D × MarkSpace d D ↦ (p.1.2, p.2.2))
  rw [Metric.tendstoUniformly_iff] at hU ⊢
  exact fun ε hε ↦ hlam.eventually (hU ε hε)

/-- **Spatial Boolean mark-space `Theorem \label{thm:main}` (sequential `ℕ` version)**:
under $\lambda_n \to \infty$, $\lambda_n^{-3} \mu_{\lambda_n} \to \mu$, and
$\lambda_n^2 Q_{\lambda_n} \to Q$, the joint pair $(L_1^o, L_2^o)$ satisfies `HasLDP` on
`FiniteMeasure (MarkSpace d D) × FiniteMeasure (MarkSpace d D × MarkSpace d D)` at speed
`invSpeed lam` with good symmetric rate function `jointSymmRate (mu.prod q) (symmConnRefMeasure ψ)`.
-/
theorem hasLDP_jointBooleanNetworkLaw_markSpace_nat {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop)
    {muLam : ℝ → Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} {qLam : ℝ → CoverageBall D → ℝ≥0∞}
    {mu : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} {q : CoverageBall D → ℝ≥0∞}
    (hmu_symm : ∀ S : Set (EuclideanSpace ℝ (Fin d)), mu (-S) = mu S)
    (hψ_cont : Continuous (fun p : CoverageBall D × CoverageBall D ↦
      asymptoticConnectionKernel mu q p.1 p.2))
    (hmu_unif : TendstoUniformly (fun r (p : CoverageBall D × CoverageBall D) ↦
      r ^ (-3 : ℝ) * (muLam r (p.1.toSet - p.2.toSet)).toReal)
      (fun p ↦ (mu (p.1.toSet - p.2.toSet)).toReal) atTop)
    (hq_unif : TendstoUniformly (fun r (b : CoverageBall D) ↦ r ^ (2 : ℝ) * (qLam r b).toReal)
      (fun b ↦ (q b).toReal) atTop)
    (hmu_bdd : ∃ M : ℝ, ∀ b₁ b₂ : CoverageBall D, (mu (b₁.toSet - b₂.toSet)).toReal ≤ M)
    (hq_bdd : ∃ K : ℝ, ∀ b : CoverageBall D, (q b).toReal ≤ K)
    {muMarkLam : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    {qMarkLam : ℕ → FiniteMeasure (CoverageBall D)}
    {muMark : FiniteMeasure (EuclideanSpace ℝ (Fin d))} {qMark : FiniteMeasure (CoverageBall D)}
    (hmu_mark : Tendsto (fun n ↦ Real.toNNReal ((lam n) ^ (-3 : ℝ)) • muMarkLam n)
      atTop (𝓝 muMark))
    (hq_mark : Tendsto (fun n ↦ Real.toNNReal ((lam n) ^ (2 : ℝ)) • qMarkLam n) atTop (𝓝 qMark))
    (hp : ∀ n, Measurable (Function.uncurry
      fun x y : MarkSpace d D ↦ connectionProb (muLam (lam n)) (qLam (lam n)) x.2 y.2)) :
    HasLDP atTop (invSpeed lam)
      (fun n ↦ jointBooleanNetworkLaw (lam n) ((muMarkLam n).prod (qMarkLam n)) (hp n))
      (jointSymmRate (muMark.prod qMark) (symmConnRefMeasure
        (fun x y : MarkSpace d D ↦ asymptoticConnectionKernel mu q x.2 y.2))) := by
  obtain ⟨hc, hb, hs, hu⟩ :=
    markSpaceKernelProps' hlam hmu_symm hψ_cont hmu_unif hq_unif hmu_bdd hq_bdd
  exact hasLDP_jointBooleanNetworkLaw_nat hlam
    (tendsto_invSpeedReal_smul_prod' hlam hmu_mark hq_mark) hp hc hb hs hu

/-- **Spatial Boolean mark-space `Theorem \label{thm:main}` (continuous `ℝ` version at speed
`invSpeedReal`)**. -/
theorem hasLDP_jointBooleanNetworkLaw_markSpace_real_of_continuousOn
    {muLam : ℝ → Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} {qLam : ℝ → CoverageBall D → ℝ≥0∞}
    {mu : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} {q : CoverageBall D → ℝ≥0∞}
    (hmu_symm : ∀ S : Set (EuclideanSpace ℝ (Fin d)), mu (-S) = mu S)
    (hψ_cont : Continuous (fun p : CoverageBall D × CoverageBall D ↦
      asymptoticConnectionKernel mu q p.1 p.2))
    (hmu_unif : TendstoUniformly (fun r (p : CoverageBall D × CoverageBall D) ↦
      r ^ (-3 : ℝ) * (muLam r (p.1.toSet - p.2.toSet)).toReal)
      (fun p ↦ (mu (p.1.toSet - p.2.toSet)).toReal) atTop)
    (hq_unif : TendstoUniformly (fun r (b : CoverageBall D) ↦ r ^ (2 : ℝ) * (qLam r b).toReal)
      (fun b ↦ (q b).toReal) atTop)
    (hmu_bdd : ∃ M : ℝ, ∀ b₁ b₂ : CoverageBall D, (mu (b₁.toSet - b₂.toSet)).toReal ≤ M)
    (hq_bdd : ∃ K : ℝ, ∀ b : CoverageBall D, (q b).toReal ≤ K)
    {muMarkLam : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    {qMarkLam : ℝ → FiniteMeasure (CoverageBall D)}
    {muMark : FiniteMeasure (EuclideanSpace ℝ (Fin d))} {qMark : FiniteMeasure (CoverageBall D)}
    (hmu_mark : Tendsto (fun lam : ℝ ↦ Real.toNNReal (lam ^ (-3 : ℝ)) • muMarkLam lam)
      atTop (𝓝 muMark))
    (hq_mark : Tendsto (fun lam : ℝ ↦ Real.toNNReal (lam ^ (2 : ℝ)) • qMarkLam lam)
      atTop (𝓝 qMark))
    {M : ℝ}
    (hmu_cont : ContinuousOn (fun lam : ℝ ↦ Real.toNNReal (lam ^ (-3 : ℝ)) • muMarkLam lam)
      (Ici M))
    (hq_cont : ContinuousOn (fun lam : ℝ ↦ Real.toNNReal (lam ^ (2 : ℝ)) • qMarkLam lam) (Ici M))
    (hp : ∀ lam : ℝ, Measurable (Function.uncurry
      fun x y : MarkSpace d D ↦ connectionProb (muLam lam) (qLam lam) x.2 y.2)) :
    HasLDP atTop invSpeedReal
      (fun lam : ℝ ↦ jointBooleanNetworkLaw lam ((muMarkLam lam).prod (qMarkLam lam)) (hp lam))
      (jointSymmRate (muMark.prod qMark) (symmConnRefMeasure
        (fun x y : MarkSpace d D ↦ asymptoticConnectionKernel mu q x.2 y.2))) := by
  obtain ⟨hc, hb, hs, hu⟩ :=
    markSpaceKernelProps' (lam := id) tendsto_id hmu_symm hψ_cont hmu_unif hq_unif hmu_bdd hq_bdd
  have hsp : invSpeedReal = fun lam : ℝ ↦ Real.toNNReal lam⁻¹ :=
    funext fun lam ↦ (toNNReal_inv_eq_invSpeedReal lam).symm
  have htight_joint :=
    isExponentiallyTight_jointBooleanNetworkLaw_markSpace_real_of_continuousOn
      hmu_mark hq_mark hmu_cont hq_cont hp
      (clamp01_bdd_of_tendstoUniformly tendsto_id hb.choose_spec hu)
  rw [hsp] at htight_joint ⊢
  refine (hasWeakLDP_real_of_nat
    (isGoodRateFunction_jointSymmRate (muMark.prod qMark) hc hb hs).lowerSemicontinuous
    fun u hu ↦ hasLDP_jointBooleanNetworkLaw_markSpace_nat hu hmu_symm hψ_cont hmu_unif
      hq_unif hmu_bdd hq_bdd (hmu_mark.comp hu) (hq_mark.comp hu) fun n ↦ hp (u n)
    ).hasLDP_of_isExponentiallyTight (tendsto_toNNReal_inv_zero' tendsto_id) htight_joint

end MarkSpaceJoint

end JointLDP

/-! ### 2. Homogeneous 3D Specialization (`Corollary \label{cor:main}`) & Edge Convergence -/

section Homogeneous3DAndConvergenceInProb

/-- Homogeneous 3D asymptotic connection kernel (`Corollary \label{cor:main}`, `main.tex:437`):
$$\Psi(b_x, b_y) = \frac{16}{9}\pi^2 r_x^3 r_y^3 \frac{\mathrm{Vol}(b_x -
b_y)}{\mathrm{Vol}(D)^2}.$$
-/
@[expose] def corMainKernel {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (volD : ℝ)
    (x y : MarkSpace d D) : ℝ :=
  16 / 9 * Real.pi ^ 2 * x.2.radius ^ 3 * y.2.radius ^ 3 *
    ((MeasureTheory.volume (x.2.toSet - y.2.toSet)).toReal / volD ^ 2)

/-- Unapplied definitional expansion of `corMainKernel`. -/
theorem corMainKernel_def {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (volD : ℝ) :
    (corMainKernel (D := D) volD) = fun x y : MarkSpace d D ↦
      16 / 9 * Real.pi ^ 2 * x.2.radius ^ 3 * y.2.radius ^ 3 *
        ((MeasureTheory.volume (x.2.toSet - y.2.toSet)).toReal / volD ^ 2) := rfl

/-- Coordinate evaluation of `corMainKernel`. -/
@[simp, grind =]
theorem corMainKernel_apply {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (volD : ℝ)
    (x y : MarkSpace d D) :
    corMainKernel volD x y =
      16 / 9 * Real.pi ^ 2 * x.2.radius ^ 3 * y.2.radius ^ 3 *
        ((MeasureTheory.volume (x.2.toSet - y.2.toSet)).toReal / volD ^ 2) := rfl

/-- Nonnegativity of `corMainKernel`. -/
theorem corMainKernel_nonneg {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (volD : ℝ)
    (x y : MarkSpace d D) : 0 ≤ corMainKernel volD x y := by
  have := Real.pi_pos; have := x.2.radius_pos; have := y.2.radius_pos
  rw [corMainKernel_apply]; positivity

/-- Endpoint swap symmetry of `corMainKernel`. -/
theorem corMainKernel_symm {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (volD : ℝ)
    (x y : MarkSpace d D) : corMainKernel volD x y = corMainKernel volD y x := by
  rw [corMainKernel_apply, corMainKernel_apply,
    show y.2.toSet - x.2.toSet = (-1 : ℝ) • (x.2.toSet - y.2.toSet) by ext z; simp,
    Measure.addHaar_smul]; simp [mul_comm, mul_left_comm, mul_assoc]

/-- Closed-form polynomial expression for `corMainKernel` in dimension $d = 3$. -/
theorem corMainKernel_fin_three_eq {D : Set (EuclideanSpace ℝ (Fin 3))} (volD : ℝ)
    (x y : MarkSpace 3 D) :
    corMainKernel volD x y =
      64 / 27 * Real.pi ^ 3 * x.2.radius ^ 3 * y.2.radius ^ 3 *
        (x.2.radius + y.2.radius) ^ 3 / volD ^ 2 := by
  have := Real.pi_pos; have := x.2.radius_pos; have := y.2.radius_pos
  rw [corMainKernel_apply, x.2.volume_toSet_sub_toSet_fin_three y.2,
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Joint continuity of `corMainKernel` on `MarkSpace 3 D × MarkSpace 3 D`. -/
theorem continuous_corMainKernel {D : Set (EuclideanSpace ℝ (Fin 3))} (volD : ℝ) :
    Continuous (Function.uncurry (corMainKernel (D := D) volD)) := by
  have heq : Function.uncurry (corMainKernel (D :=
    D) volD) = fun p : MarkSpace 3 D × MarkSpace 3 D ↦
      64 / 27 * Real.pi ^ 3 * p.1.2.radius ^ 3 * p.2.2.radius ^ 3 *
        (p.1.2.radius + p.2.2.radius) ^ 3 / volD ^ 2 := by
    ext ⟨x, y⟩; exact corMainKernel_fin_three_eq volD x y
  rw [heq]
  have hr₁ : Continuous (fun p : MarkSpace 3 D × MarkSpace 3 D ↦ p.1.2.radius) :=
    CoverageBall.continuous_radius.comp (continuous_snd.comp continuous_fst)
  have hr₂ : Continuous (fun p : MarkSpace 3 D × MarkSpace 3 D ↦ p.2.2.radius) :=
    CoverageBall.continuous_radius.comp (continuous_snd.comp continuous_snd)
  exact (((((continuous_const.mul (hr₁.pow 3)).mul (hr₂.pow 3)).mul
    ((hr₁.add hr₂).pow 3))).div_const _)

/-- Uniform upper bound on `corMainKernel` when $D \subseteq \mathbb{R}^3$ is bounded. -/
theorem corMainKernel_le_of_isBounded {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD : Bornology.IsBounded D) (volD : ℝ) (x y : MarkSpace 3 D) :
    corMainKernel volD x y ≤
      512 / 27 * Real.pi ^ 3 * (Metric.diam D) ^ 9 / volD ^ 2 := by
  have := Real.pi_pos; have := x.2.radius_pos; have := y.2.radius_pos
  have hx := x.2.radius_le_diam hD
  have hy := y.2.radius_le_diam hD
  rw [corMainKernel_fin_three_eq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg volD)
  calc 64 / 27 * Real.pi ^ 3 * x.2.radius ^ 3 * y.2.radius ^ 3 * (x.2.radius + y.2.radius) ^ 3
      ≤ 64 / 27 * Real.pi ^ 3 * (Metric.diam D) ^ 3 * (Metric.diam D) ^ 3 *
          (Metric.diam D + Metric.diam D) ^ 3 := by gcongr
    _ = 512 / 27 * Real.pi ^ 3 * (Metric.diam D) ^ 9 := by ring

private lemma toNNReal_rpow_smul_eq' {α : Type*} [MeasurableSpace α]
    {p q : ℝ} (hpq : p + q = 0) (μ : FiniteMeasure α) {lam : ℝ} (hlam : 0 < lam) :
    Real.toNNReal (lam ^ p) • (Real.toNNReal (lam ^ q) • μ) = μ := by
  rw [smul_smul, ← Real.toNNReal_mul (by positivity), ← Real.rpow_add hlam,
    hpq, Real.rpow_zero, Real.toNNReal_one, one_smul]

/-- Measurability of the homogeneous 3D Boolean connection probability kernel. -/
theorem measurable_corMainConnProb {D : Set (EuclideanSpace ℝ (Fin 3))} (volD lam : ℝ) :
    Measurable (Function.uncurry fun x y : MarkSpace 3 D ↦
      connectionProb (fun S ↦ ENNReal.ofReal (lam ^ (3 : ℝ)) * MeasureTheory.volume S)
        (fun b ↦ ENNReal.ofReal (lam ^ (-2 : ℝ) * (4 / 3 * Real.pi * b.radius ^ 3 / volD)))
        x.2 y.2) := by
  let muL : Measure (EuclideanSpace ℝ (Fin 3)) :=
    ENNReal.ofReal (lam ^ (3 : ℝ)) • MeasureTheory.volume
  have hmuL : (fun S : Set (EuclideanSpace ℝ (Fin 3)) ↦
      ENNReal.ofReal (lam ^ (3 : ℝ)) * MeasureTheory.volume S) = fun S ↦ muL S := rfl
  rw [hmuL]
  refine (measurable_connectionProb muL ?_).comp (measurable_snd.prodMap measurable_snd)
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul
    ((measurable_const.mul (CoverageBall.continuous_radius.measurable.pow_const 3)).div_const _))

/-- **Homogeneous 3D Boolean network LDP (`Corollary \label{cor:main}`, `main.tex:421-440`)**:
on a bounded domain $D \subseteq \mathbb{R}^3$ with `0 < volD`, spatial intensity
$\mu_\lambda(dx) = \lambda^3\,dx$, and cubic-radius coverage weights
$Q_\lambda(db_x) = \frac{4}{3}\pi r_x^3 / (\lambda^2 \mathrm{Vol}(D))$, the empirical pair
$(L_1^o, L_2^o)$ satisfies `HasLDP` at speed `invSpeedReal` with good symmetric rate function
`jointSymmRate (muMark.prod qMark) (symmConnRefMeasure (corMainKernel volD))`. -/
theorem hasLDP_corMain_3d {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : Bornology.IsBounded D)
    {volD : ℝ} (hvolD : 0 < volD)
    (muMark : FiniteMeasure (EuclideanSpace ℝ (Fin 3))) (qMark : FiniteMeasure (CoverageBall D)) :
    HasLDP atTop invSpeedReal
      (fun lam : ℝ ↦ jointBooleanNetworkLaw lam
        ((Real.toNNReal (lam ^ (3 : ℝ)) • muMark).prod
          (Real.toNNReal (lam ^ (-2 : ℝ)) • qMark))
        (measurable_corMainConnProb volD lam))
      (jointSymmRate (muMark.prod qMark) (symmConnRefMeasure (corMainKernel volD))) := by
  let muLam : ℝ → Set (EuclideanSpace ℝ (Fin 3)) → ℝ≥0∞ :=
    fun r S ↦ ENNReal.ofReal (r ^ (3 : ℝ)) * MeasureTheory.volume S
  let qLam : ℝ → CoverageBall D → ℝ≥0∞ :=
    fun r b ↦ ENNReal.ofReal (r ^ (-2 : ℝ) * (4 / 3 * Real.pi * b.radius ^ 3 / volD))
  let mu : Set (EuclideanSpace ℝ (Fin 3)) → ℝ≥0∞ := fun S ↦ MeasureTheory.volume S
  let q : CoverageBall D → ℝ≥0∞ :=
    fun b ↦ ENNReal.ofReal (4 / 3 * Real.pi * b.radius ^ 3 / volD)
  have hker : (fun x y : MarkSpace 3 D ↦ asymptoticConnectionKernel mu q x.2 y.2) =
      corMainKernel volD := by
    ext x y
    exact homogeneousVolumeKernel_eq volD hvolD mu (fun _ ↦ rfl) q (fun b ↦ by
      have := Real.pi_pos; have := b.radius_pos
      exact ENNReal.toReal_ofReal (by positivity)) x.2 y.2
  rw [← hker]
  refine hasLDP_jointBooleanNetworkLaw_markSpace_real_of_continuousOn
    (muLam := muLam) (qLam := qLam) (mu := mu) (q := q)
    (fun S ↦ by
      dsimp only [mu]
      rw [show -S = (-1 : ℝ) • S by ext z; simp, Measure.addHaar_smul]; simp)
    (by
      have heq : (fun p : CoverageBall D × CoverageBall D ↦
          asymptoticConnectionKernel mu q p.1 p.2) = fun p ↦
          64 / 27 * Real.pi ^ 3 * p.1.radius ^ 3 * p.2.radius ^ 3 *
            (p.1.radius + p.2.radius) ^ 3 / volD ^ 2 := by
        ext ⟨b₁, b₂⟩
        have h1 := homogeneousVolumeKernel_eq volD hvolD mu (fun _ ↦ rfl) q (fun b ↦ by
          have := Real.pi_pos; have := b.radius_pos
          exact ENNReal.toReal_ofReal (by positivity)) b₁ b₂
        have h2 := corMainKernel_fin_three_eq volD (D := D) (b₁.center, b₁) (b₂.center, b₂)
        rw [corMainKernel_apply] at h2; exact h1.trans h2
      rw [heq]
      have hr₁ : Continuous (fun p : CoverageBall D × CoverageBall D ↦ p.1.radius) :=
        CoverageBall.continuous_radius.comp continuous_fst
      have hr₂ : Continuous (fun p : CoverageBall D × CoverageBall D ↦ p.2.radius) :=
        CoverageBall.continuous_radius.comp continuous_snd
      exact (((((continuous_const.mul (hr₁.pow 3)).mul (hr₂.pow 3)).mul
        ((hr₁.add hr₂).pow 3))).div_const _))
    (by
      rw [Metric.tendstoUniformly_iff]; intro ε hε
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr ⟨b₁, b₂⟩
      have hvol : (muLam r (b₁.toSet - b₂.toSet)).toReal =
          r ^ (3 : ℝ) * (mu (b₁.toSet - b₂.toSet)).toReal := by
        dsimp only [muLam, mu]
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      rw [Real.dist_eq, hvol, ← mul_assoc, ← Real.rpow_add hr,
        show (-3 : ℝ) + 3 = 0 by norm_num, Real.rpow_zero, one_mul, sub_self, abs_zero]
      exact hε)
    (by
      rw [Metric.tendstoUniformly_iff]; intro ε hε
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr b
      have := Real.pi_pos; have := b.radius_pos
      have hqb : (qLam r b).toReal = r ^ (-2 : ℝ) * (q b).toReal := by
        dsimp only [qLam, q]
        rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
      rw [Real.dist_eq, hqb, ← mul_assoc, ← Real.rpow_add hr,
        show (2 : ℝ) + -2 = 0 by norm_num, Real.rpow_zero, one_mul, sub_self, abs_zero]
      exact hε)
    ⟨4 / 3 * Real.pi * (2 * Metric.diam D) ^ 3, fun b₁ b₂ ↦ by
      have := Real.pi_pos; have := b₁.radius_pos; have := b₂.radius_pos
      dsimp only [mu]
      rw [b₁.volume_toSet_sub_toSet_fin_three b₂, ENNReal.toReal_ofReal (by positivity)]
      have h1 := b₁.radius_le_diam hD; have h2 := b₂.radius_le_diam hD
      gcongr; linarith⟩
    ⟨4 / 3 * Real.pi * (Metric.diam D) ^ 3 / volD, fun b ↦ by
      have := Real.pi_pos; have := b.radius_pos
      dsimp only [q]
      rw [ENNReal.toReal_ofReal (by positivity)]
      have h1 := b.radius_le_diam hD
      gcongr⟩
    (tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦
      (toNNReal_rpow_smul_eq' (by norm_num : (-3 : ℝ) + 3 = 0) muMark hr).symm))
    (tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hr ↦
      (toNNReal_rpow_smul_eq' (by norm_num : (2 : ℝ) + (-2) = 0) qMark hr).symm))
    (M := 1)
    (ContinuousOn.congr (f := fun _ ↦ muMark) continuousOn_const fun _ hr ↦
      toNNReal_rpow_smul_eq' (by norm_num) muMark (lt_of_lt_of_le zero_lt_one hr))
    (ContinuousOn.congr (f := fun _ ↦ qMark) continuousOn_const fun _ hr ↦
      toNNReal_rpow_smul_eq' (by norm_num) qMark (lt_of_lt_of_le zero_lt_one hr))
    (measurable_corMainConnProb volD)

private lemma biInf_pos_of_isClosed {X : Type*} [TopologicalSpace X] {I : X → ℝ≥0∞}
    (hI : IsGoodRateFunction I) {x₀ : X} (hzero : ∀ x, I x = 0 ↔ x = x₀)
    {F : Set X} (hF : IsClosed F) (hx₀ : x₀ ∉ F) :
    0 < ⨅ x ∈ F, I x := by
  have hbiInf : sInf (I '' F) = ⨅ x ∈ F, I x :=
    le_antisymm (le_iInf₂ fun y hy ↦ sInf_le ⟨y, hy, rfl⟩)
      (le_sInf <| by rintro _ ⟨y, hy, rfl⟩; exact iInf₂_le y hy)
  rw [← hbiInf]
  by_cases h1 : ∃ y₁ ∈ F, I y₁ ≤ 1
  · obtain ⟨y₁, hy₁_F, hy₁_le⟩ := h1
    let K : Set X := {y : X | I y ≤ 1} ∩ F
    have hKcpt : IsCompact K := (hI.isCompact_sublevel 1 (by simp)).inter_right hF
    have hy₁_K : y₁ ∈ K := ⟨hy₁_le, hy₁_F⟩
    obtain ⟨y₀, hy₀_K, hmin⟩ :=
      (hI.lowerSemicontinuous.lowerSemicontinuousOn K).exists_isMinOn (⟨y₁,
        hy₁_K⟩ : K.Nonempty) hKcpt
    have hy₀_pos : 0 < I y₀ := pos_iff_ne_zero.2 fun h0 ↦ hx₀ ((hzero y₀).1 h0 ▸ hy₀_K.2)
    refine lt_of_lt_of_le hy₀_pos (le_sInf ?_)
    rintro _ ⟨y, hy_F, rfl⟩
    by_cases hy : I y ≤ 1
    · exact hmin ⟨hy, hy_F⟩
    · exact (hmin hy₁_K).trans (hy₁_le.trans (not_le.1 hy).le)
  · push Not at h1
    refine lt_of_lt_of_le zero_lt_one (le_sInf ?_)
    rintro _ ⟨y, hy_F, rfl⟩
    exact (h1 y hy_F).le

/-- **Convergence in probability from `HasLDP` at a unique zero**: if `(P i)` satisfies
`HasLDP l ε P I` with good rate function `I` vanishing uniquely at `x₀`, and `f : X → Y` is
continuous, then for every `δ > 0`, `(P i).real {x | δ ≤ dist (f x) (f x₀)} → 0` along `l`. -/
theorem tendsto_measureReal_dist_ge_zero_of_hasLDP {ι X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]
    {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    {P : ι → Measure X} {I : X → ℝ≥0∞}
    (h : HasLDP l ε P I) (hI : IsGoodRateFunction I)
    {x₀ : X} (hzero : ∀ x, I x = 0 ↔ x = x₀)
    {f : X → Y} (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i ↦ (P i).real {x : X | δ ≤ dist (f x) (f x₀)}) l (𝓝 0) := by
  let F : Set X := {x : X | δ ≤ dist (f x) (f x₀)}
  have hF : IsClosed F := isClosed_le continuous_const (hf.dist continuous_const)
  have hx₀ : x₀ ∉ F := by simp [F, hδ.not_ge]
  let m : ℝ≥0∞ := ⨅ x ∈ F, I x
  have hm_pos : 0 < m := biInf_pos_of_isClosed hI hzero hF hx₀
  let r_nn : ℝ≥0 := if m = ⊤ then (1 : ℝ≥0) else Real.toNNReal (m.toReal / 2)
  have hr_pos : 0 < (r_nn : ℝ) := by
    dsimp only [r_nn]; split_ifs with htop
    · exact zero_lt_one
    · have htr : 0 < m.toReal := ENNReal.toReal_pos hm_pos.ne' htop
      rw [Real.coe_toNNReal _ (half_pos htr).le]
      exact half_pos htr
  have hr_lt : (r_nn : ℝ≥0∞) < m := by
    dsimp only [r_nn]; split_ifs with htop
    · rw [htop]; exact ENNReal.coe_lt_top
    · have htr : 0 < m.toReal := ENNReal.toReal_pos hm_pos.ne' htop
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (half_pos htr).le]
      conv_rhs => rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff htr).2 (half_lt_self htr)
  have hlt_ereal : -(↑m : EReal) < (-(r_nn : ℝ) : EReal) := by
    have h1 : ((r_nn : ℝ≥0∞) : EReal) < (↑m : EReal) :=
      EReal.coe_ennreal_lt_coe_ennreal_iff.2 hr_lt
    have h2 : ((r_nn : ℝ≥0∞) : EReal) = ((r_nn : ℝ) : EReal) := rfl
    rw [h2] at h1
    exact EReal.neg_lt_neg_iff.2 h1
  have hev : ∀ᶠ i in l, ((ε i : ℝ) : EReal) * ENNReal.log (P i F) < (-(r_nn : ℝ) : EReal) :=
    eventually_lt_of_limsup_lt ((h.upper_bound F hF).trans_lt hlt_ereal)
  have hev_pos : ∀ᶠ i in l, 0 < (ε i : ℝ) := hev.mono fun i hi ↦ by
    by_contra hle
    have h0 : (ε i : ℝ) = 0 := le_antisymm (not_lt.1 hle) (ε i).2
    rw [h0, EReal.coe_zero, zero_mul] at hi
    exact (EReal.coe_lt_coe_iff.2 (neg_lt_zero.2 hr_pos)).not_gt hi
  have hev_le : ∀ᶠ i in l, (P i).real F ≤ Real.exp (-(r_nn : ℝ) / (ε i : ℝ)) := by
    filter_upwards [hev, hev_pos] with i hi hεi
    by_contra hnot
    have hlt : Real.exp (-(r_nn : ℝ) / (ε i : ℝ)) < (P i).real F := not_le.1 hnot
    have hreal_pos : 0 < (P i).real F := (Real.exp_pos _).trans hlt
    obtain ⟨_, hP_top⟩ := ENNReal.toReal_pos_iff.1 hreal_pos
    have hlog_eq : ENNReal.log (P i F) = ((Real.log ((P i).real F) : ℝ) : EReal) := by
      have h1 : P i F = ENNReal.ofReal ((P i).real F) := (ENNReal.ofReal_toReal hP_top.ne).symm
      rw [h1, ENNReal.log_ofReal_of_pos hreal_pos]
    rw [hlog_eq, ← EReal.coe_mul, ← EReal.coe_neg, EReal.coe_lt_coe_iff] at hi
    have hlog_lt : Real.log ((P i).real F) < -(r_nn : ℝ) / (ε i : ℝ) := by
      rw [lt_div_iff₀ hεi, mul_comm]; exact hi
    have hlog_le : -(r_nn : ℝ) / (ε i : ℝ) ≤ Real.log ((P i).real F) := by
      simpa using Real.log_le_log (Real.exp_pos _) hlt.le
    exact hlog_lt.not_ge hlog_le
  have hexp_zero : Tendsto (fun i ↦ Real.exp (-(r_nn : ℝ) / (ε i : ℝ))) l (𝓝 0) := by
    have hnhds : Tendsto (fun i ↦ (ε i : ℝ)) l (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨NNReal.tendsto_coe.2 hε, hev_pos⟩
    have hinv : Tendsto (fun i ↦ (ε i : ℝ)⁻¹) l atTop :=
      tendsto_inv_nhdsGT_zero.comp hnhds
    have hdiv : Tendsto (fun i ↦ -(r_nn : ℝ) / (ε i : ℝ)) l atBot := by
      rw [show (fun i ↦ -(r_nn : ℝ) / (ε i : ℝ)) = fun i ↦ -((r_nn : ℝ) * (ε i : ℝ)⁻¹) by
        ext i; ring]
      exact Filter.tendsto_neg_atTop_atBot.comp (hinv.const_mul_atTop hr_pos)
    exact Real.tendsto_exp_atBot.comp hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hev_le

/-- Exact relation between `connFiniteMeasureOfEdges` total mass and the edge count `|E|` of a
graph `A` on `Fin k`: for `lam > 0`, `2⁻¹ * (connFiniteMeasureOfEdges lam k z A).mass = |E| / lam`.
-/
theorem connFiniteMeasureOfEdges_mass_div_two {Z : Type*} [MeasurableSpace Z]
    {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (z : ℕ → Z)
    (A : {e : Fin k × Fin k // e.1 < e.2} → Bool) :
    2⁻¹ * ((connFiniteMeasureOfEdges lam k z A).mass : ℝ) =
      ((Finset.univ.filter fun e ↦ A e = true).card : ℝ) / lam := by
  have hint := integral_connFiniteMeasureOfEdges lam k z A (g := fun _ ↦ (1 : ℝ)) measurable_const
  rw [integral_const, smul_eq_mul, mul_one, Measure.real,
    ← (connFiniteMeasureOfEdges lam k z A).ennreal_mass, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (inv_nonneg.2 hlam.le)] at hint
  rw [hint, Finset.card_filter]
  have hsum : (∑ e : {e : Fin k × Fin k // e.1 < e.2}, if A e = true then (1 + 1 : ℝ) else 0) =
      2 * ∑ e : {e : Fin k × Fin k // e.1 < e.2},
        ((if A e = true then 1 else 0 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> norm_num
  rw [hsum, Nat.cast_sum]; ring

/-- Total mass of `symmConnRefMeasure ψ ν` as an integral against `ν.prod ν`. -/
theorem symmConnRefMeasure_mass_eq_integral {Z : Type*} [MeasurableSpace Z]
    (ν : FiniteMeasure Z) {ψ : Z → Z → ℝ}
    (hψ_meas : Measurable (Function.uncurry ψ))
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) :
    ((symmConnRefMeasure ψ ν).mass : ℝ) =
      ∫ q : Z × Z, ψ q.1 q.2 ∂((ν : Measure Z).prod (ν : Measure Z)) := by
  obtain ⟨B, hB⟩ := hψ_bdd
  have hm : ((symmConnRefMeasure ψ ν).mass : ℝ) =
      ((symmConnRefMeasure ψ ν : Measure (Z × Z)) Set.univ).toReal := by
    rw [← (symmConnRefMeasure ψ ν).ennreal_mass, ENNReal.coe_toReal]
  rw [hm, symmConnRefMeasure_toMeasure ψ ν ⟨B, hB⟩,
    MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, FiniteMeasure.toMeasure_prod]
  have hint : Integrable (fun q : Z × Z ↦ ψ q.1 q.2)
      ((ν : Measure Z).prod (ν : Measure Z)) :=
    Integrable.of_bound hψ_meas.aestronglyMeasurable B (Eventually.of_forall fun q : Z × Z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hB q.1 q.2).1]; exact (hB q.1 q.2).2)
  exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun q : Z × Z ↦ (hB q.1 q.2).1)
    hint.aestronglyMeasurable).symm

/-- **Convergence in probability of scaled edge count $|E|/\lambda = \frac{1}{2}\|L_2^o\|$** on
any Polish Borel space `Z`: under `HasLDP l ε P (jointSymmRate ν (symmConnRefMeasure ψ))`,
`2⁻¹ * (q.2.mass : ℝ)` converges in probability to
$\frac{1}{2} \iint \Psi(u, v) \, \nu(du)\,\nu(dv)$. -/
theorem tendsto_edgeMass_div_two_in_prob {ι Z : Type*}
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {l : Filter ι} {ε : ι → ℝ≥0} (hε : Tendsto ε l (𝓝 0))
    {P : ι → Measure (FiniteMeasure Z × FiniteMeasure (Z × Z))}
    {ν : FiniteMeasure Z} {ψ : Z → Z → ℝ}
    (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) (hψ_symm : ∀ u v, ψ u v = ψ v u)
    (hLDP : HasLDP l ε P (jointSymmRate ν (symmConnRefMeasure ψ)))
    (hI : IsGoodRateFunction (jointSymmRate ν (symmConnRefMeasure ψ)))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i ↦ (P i).real {q : FiniteMeasure Z × FiniteMeasure (Z × Z) |
      δ ≤ |2⁻¹ * (q.2.mass : ℝ) -
        2⁻¹ * ∫ p : Z × Z, ψ p.1 p.2 ∂((ν : Measure Z).prod (ν : Measure Z))|}) l (𝓝 0) := by
  let x₀ : FiniteMeasure Z × FiniteMeasure (Z × Z) := (ν, symmConnRefMeasure ψ ν)
  have hzero : ∀ x, jointSymmRate ν (symmConnRefMeasure ψ) x = 0 ↔ x = x₀ := fun x ↦ by
    rcases x with ⟨ω, pi₀⟩
    rw [jointSymmRate_eq_zero_iff]
    refine ⟨fun ⟨h1, _, h2⟩ ↦ ?_, fun h ↦ ?_⟩
    · dsimp only at h1 h2
      rcases h1 with rfl
      exact Prod.ext rfl h2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨rfl, isSymmetricFiniteMeasure_symmConnRefMeasure ψ _ hψ_cont.measurable hψ_symm, rfl⟩
  let f : FiniteMeasure Z × FiniteMeasure (Z × Z) → ℝ := fun q ↦ 2⁻¹ * (q.2.mass : ℝ)
  have hf_cont : Continuous f :=
    continuous_const.mul
      (NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp continuous_snd))
  have hfx₀ : f x₀ = 2⁻¹ * ∫ p : Z × Z, ψ p.1 p.2 ∂((ν : Measure Z).prod (ν : Measure Z)) := by
    dsimp only [f, x₀]
    rw [symmConnRefMeasure_mass_eq_integral ν hψ_cont.measurable hψ_bdd]
  simpa only [f, hfx₀, Real.dist_eq] using
    tendsto_measureReal_dist_ge_zero_of_hasLDP hε hLDP hI hzero hf_cont hδ

private lemma half_integral_corMainKernel_eq {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD : Bornology.IsBounded D) (volD : ℝ)
    (muMark : FiniteMeasure (EuclideanSpace ℝ (Fin 3))) (qMark : FiniteMeasure (CoverageBall D)) :
    2⁻¹ * ∫ p : MarkSpace 3 D × MarkSpace 3 D, corMainKernel volD p.1 p.2
      ∂(((muMark.prod qMark : FiniteMeasure (MarkSpace 3 D)) : Measure (MarkSpace 3 D)).prod
        ((muMark.prod qMark : FiniteMeasure (MarkSpace 3 D)) : Measure (MarkSpace 3 D))) =
      8 / 9 * Real.pi ^ 2 / volD ^ 2 *
        ∫ _x, ∫ b₁ : CoverageBall D, ∫ _y, ∫ b₂ : CoverageBall D,
          b₁.radius ^ 3 * b₂.radius ^ 3 *
            (MeasureTheory.volume (b₁.toSet - b₂.toSet)).toReal
          ∂(qMark : Measure (CoverageBall D))
          ∂(muMark : Measure (EuclideanSpace ℝ (Fin 3)))
          ∂(qMark : Measure (CoverageBall D))
          ∂(muMark : Measure (EuclideanSpace ℝ (Fin 3))) := by
  have hc := continuous_corMainKernel (D := D) volD
  let B : ℝ := 512 / 27 * Real.pi ^ 3 * (Metric.diam D) ^ 9 / volD ^ 2
  have hB : ∀ u v : MarkSpace 3 D, 0 ≤ corMainKernel volD u v ∧ corMainKernel volD u v ≤ B :=
    fun u v ↦ ⟨corMainKernel_nonneg volD u v, corMainKernel_le_of_isBounded hD volD u v⟩
  let μ := (muMark : Measure (EuclideanSpace ℝ (Fin 3))).prod (qMark : Measure (CoverageBall D))
  have hint_full : Integrable (fun p : MarkSpace 3 D × MarkSpace 3 D ↦
      corMainKernel volD p.1 p.2) (μ.prod μ) :=
    Integrable.of_bound hc.measurable.aestronglyMeasurable B (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hB p.1 p.2).1]; exact (hB p.1 p.2).2)
  have hint_inner : ∀ u : MarkSpace 3 D,
      Integrable (fun v : MarkSpace 3 D ↦ corMainKernel volD u v) μ := fun u ↦
    Integrable.of_bound
      (hc.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      B (Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hB u v).1]; exact (hB u v).2)
  have hfub1 : ∫ p : MarkSpace 3 D × MarkSpace 3 D, corMainKernel volD p.1 p.2 ∂(μ.prod μ) =
      ∫ u : MarkSpace 3 D, (∫ v : MarkSpace 3 D, corMainKernel volD u v ∂μ) ∂μ :=
    integral_prod _ hint_full
  have hfub2 : (fun u : MarkSpace 3 D ↦ ∫ v : MarkSpace 3 D, corMainKernel volD u v ∂μ) =
      fun u ↦ ∫ _y, ∫ b₂ : CoverageBall D, corMainKernel volD u (_y, b₂)
        ∂(qMark : Measure (CoverageBall D)) ∂(muMark : Measure (EuclideanSpace ℝ (Fin 3))) :=
    funext fun u ↦ integral_prod _ (hint_inner u)
  have hfub3 : Integrable (fun u : MarkSpace 3 D ↦
      ∫ _y, ∫ b₂ : CoverageBall D, corMainKernel volD u (_y, b₂)
        ∂(qMark : Measure (CoverageBall D)) ∂(muMark : Measure (EuclideanSpace ℝ (Fin 3)))) μ := by
    rw [← hfub2]; exact hint_full.integral_prod_left
  rw [FiniteMeasure.toMeasure_prod]
  change 2⁻¹ * ∫ p : MarkSpace 3 D × MarkSpace 3 D, corMainKernel volD p.1 p.2 ∂(μ.prod μ) = _
  rw [hfub1, hfub2, integral_prod _ hfub3]
  have hinner :
      (fun x ↦ ∫ b₁ : CoverageBall D, ∫ _y, ∫ b₂ : CoverageBall D,
        corMainKernel volD (x, b₁) (_y, b₂)
        ∂(qMark : Measure (CoverageBall D))
        ∂(muMark : Measure (EuclideanSpace ℝ (Fin 3)))
        ∂(qMark : Measure (CoverageBall D))) =
      fun _x ↦ ∫ b₁ : CoverageBall D, ∫ _y, ∫ b₂ : CoverageBall D,
        16 / 9 * Real.pi ^ 2 / volD ^ 2 *
          (b₁.radius ^ 3 * b₂.radius ^ 3 * (MeasureTheory.volume (b₁.toSet - b₂.toSet)).toReal)
        ∂(qMark : Measure (CoverageBall D))
        ∂(muMark : Measure (EuclideanSpace ℝ (Fin 3)))
        ∂(qMark : Measure (CoverageBall D)) := by
    ext x
    refine integral_congr_ae (Eventually.of_forall fun b₁ ↦
      integral_congr_ae (Eventually.of_forall fun y ↦
        integral_congr_ae (Eventually.of_forall fun b₂ ↦ ?_)))
    dsimp only
    rw [corMainKernel_apply]; ring
  rw [hinner]
  simp_rw [integral_const_mul]
  ring

/-- **Post-corollary convergence in probability (`main.tex:441`)**: in the homogeneous 3D
setting of `Corollary \label{cor:main}`, the scaled empirical connectivity mass
$|E|/\lambda = \frac{1}{2}\|L_2^o\|$ converges in probability to
$$\frac{8\pi^2}{9\mathrm{Vol}(D)^2}
\int_{D \times \mathcal{B}} \int_{D \times \mathcal{B}}
r_x^3 r_y^3 \mathrm{Vol}(b_x - b_y) \, Q(db_x)\,Q(db_y)\,dx\,dy.$$ -/
theorem tendsto_edgePerDevice_corMain_3d_in_prob
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : Bornology.IsBounded D)
    {volD : ℝ} (hvolD : 0 < volD)
    (muMark : FiniteMeasure (EuclideanSpace ℝ (Fin 3))) (qMark : FiniteMeasure (CoverageBall D))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun lam : ℝ ↦ (jointBooleanNetworkLaw lam
        ((Real.toNNReal (lam ^ (3 : ℝ)) • muMark).prod
          (Real.toNNReal (lam ^ (-2 : ℝ)) • qMark))
        (measurable_corMainConnProb volD lam)).real
      {q : FiniteMeasure (MarkSpace 3 D) × FiniteMeasure (MarkSpace 3 D × MarkSpace 3 D) |
        δ ≤ |2⁻¹ * (q.2.mass : ℝ) -
          8 / 9 * Real.pi ^ 2 / volD ^ 2 *
            ∫ _x, ∫ b₁ : CoverageBall D, ∫ _y, ∫ b₂ : CoverageBall D,
              b₁.radius ^ 3 * b₂.radius ^ 3 *
                (MeasureTheory.volume (b₁.toSet - b₂.toSet)).toReal
              ∂(qMark : Measure (CoverageBall D))
              ∂(muMark : Measure (EuclideanSpace ℝ (Fin 3)))
              ∂(qMark : Measure (CoverageBall D))
              ∂(muMark : Measure (EuclideanSpace ℝ (Fin 3)))|})
      atTop (𝓝 0) := by
  have hc := continuous_corMainKernel (D := D) volD
  have hb : ∃ B : ℝ, ∀ u v : MarkSpace 3 D,
      0 ≤ corMainKernel volD u v ∧ corMainKernel volD u v ≤ B :=
    ⟨512 / 27 * Real.pi ^ 3 * (Metric.diam D) ^ 9 / volD ^ 2, fun u v ↦
      ⟨corMainKernel_nonneg volD u v, corMainKernel_le_of_isBounded hD volD u v⟩⟩
  have hs : ∀ u v : MarkSpace 3 D, corMainKernel volD u v = corMainKernel volD v u :=
    corMainKernel_symm volD
  have hLDP := hasLDP_corMain_3d hD hvolD muMark qMark
  have hI := isGoodRateFunction_jointSymmRate (muMark.prod qMark) hc hb hs
  have hconv := tendsto_edgeMass_div_two_in_prob tendsto_invSpeedReal_zero hc hb hs hLDP hI hδ
  simpa only [half_integral_corMainKernel_eq hD volD muMark qMark] using hconv

end Homogeneous3DAndConvergenceInProb

/-! ### 3. Source Discrepancy Disproofs and 3D Witness -/

section DisproofsAndWitnesses

private lemma klDiv_restrict_le_univ {α : Type*} [MeasurableSpace α]
    (ν : FiniteMeasure α) {S : Set α} (hS : MeasurableSet S) :
    klDiv ((ν : Measure α).restrict S) (ν : Measure α) ≤ (ν : Measure α) Set.univ := by
  rw [klDiv_eq_lintegral_klFun_of_ac (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)]
  have h_ae : (fun q ↦ ENNReal.ofReal
      (klFun (((ν : Measure α).restrict S).rnDeriv (ν : Measure α) q).toReal)) =ᵐ[
        (ν : Measure α)]
      fun q ↦ ENNReal.ofReal (klFun (S.indicator (1 : α → ℝ≥0∞) q).toReal) :=
    (Measure.rnDeriv_restrict_self (ν : Measure α) hS).mono fun q hq ↦ by simp only [hq]
  rw [lintegral_congr_ae h_ae]
  calc ∫⁻ q, ENNReal.ofReal (klFun (S.indicator (1 : α → ℝ≥0∞) q).toReal) ∂(ν : Measure α)
      ≤ ∫⁻ _q, (1 : ℝ≥0∞) ∂(ν : Measure α) := lintegral_mono fun q ↦ by
        by_cases hq : q ∈ S <;> simp [hq, klFun_one, klFun_zero]
    _ = (ν : Measure α) Set.univ := by simp

private lemma unsymmRate_ne_jointSymmRate_of_disjoint_open {Z : Type*}
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (ν : FiniteMeasure Z) (ψ : Z → Z → ℝ) {U V : Set Z}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hpos : 0 < (symmConnRefMeasure ψ ν : Measure (Z × Z)) (U ×ˢ V)) :
    (fun q : FiniteMeasure Z × FiniteMeasure (Z × Z) ↦
      klDiv (q.1 : Measure Z) (ν : Measure Z) +
        conditionalRate (symmConnRefMeasure ψ q.1 : Measure (Z × Z))
          (q.2 : Measure (Z × Z))) ≠
      jointSymmRate ν (symmConnRefMeasure ψ) := by
  intro heq
  let ν₂ : FiniteMeasure (Z × Z) := symmConnRefMeasure ψ ν
  let S : Set (Z × Z) := U ×ˢ V
  have hS_meas : MeasurableSet S := hU.measurableSet.prod hV.measurableSet
  let piS : FiniteMeasure (Z × Z) := ⟨(ν₂ : Measure (Z × Z)).restrict S, inferInstance⟩
  have hpiS_not_symm : ¬ IsSymmetricFiniteMeasure piS := by
    intro hsym
    have hdisj : S ∩ Prod.swap ⁻¹' S = ∅ := by
      ext ⟨x, y⟩
      simp only [S, mem_inter_iff, mem_prod, mem_preimage, Prod.swap_prod_mk,
        mem_empty_iff_false, iff_false, not_and]
      intro ⟨hxU, _⟩ _ hxV; exact hUV.le_bot ⟨hxU, hxV⟩
    have hmap0 : ((piS : Measure (Z × Z)).map Prod.swap) S = 0 := by
      rw [Measure.map_apply measurable_swap hS_meas]
      change ((ν₂ : Measure (Z × Z)).restrict S) (Prod.swap ⁻¹' S) = 0
      rw [Measure.restrict_apply (measurable_swap hS_meas), Set.inter_comm _ S, hdisj,
        measure_empty]
    have hpiS_val : (piS : Measure (Z × Z)) S = (ν₂ : Measure (Z × Z)) S := by
      change ((ν₂ : Measure (Z × Z)).restrict S) S = (ν₂ : Measure (Z × Z)) S
      rw [Measure.restrict_apply hS_meas, Set.inter_self]
    rw [(isSymmetricFiniteMeasure_iff piS).1 hsym, hpiS_val] at hmap0
    exact hpos.ne' hmap0
  have hbad_ne_top :
      klDiv (ν : Measure Z) (ν : Measure Z) +
        conditionalRate (ν₂ : Measure (Z × Z)) (piS : Measure (Z × Z)) ≠ ∞ := by
    rw [klDiv_self, zero_add, conditionalRate_def]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)
      (lt_of_le_of_lt (klDiv_restrict_le_univ ν₂ hS_meas) (measure_lt_top _ _)).ne
  have hgood_top : jointSymmRate ν (symmConnRefMeasure ψ) (ν, piS) = ∞ := by
    rw [jointSymmRate_apply, klDiv_self, zero_add, conditionalSymmRate_of_not_symm hpiS_not_symm]
  exact hbad_ne_top ((congrFun heq (ν, piS)).trans hgood_top)

/-- **Source discrepancy disproof for `Theorem \label{thm:main}` (omitted swap symmetry on
$\pi$)**: whenever `symmConnRefMeasure ψ ν` charges an off-diagonal point `q₀` (`q₀.1 ≠ q₀.2`),
replacing `conditionalSymmRate` by `conditionalRate` in the joint rate function fails `HasLDP`
for `jointBooleanNetworkLaw`. -/
theorem not_hasLDP_jointBooleanNetworkLaw_unsymmRate {Z : Type*}
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {lam : ι → ℝ} (hlam : Tendsto lam l atTop)
    {Λ : ι → FiniteMeasure Z} {ν : FiniteMeasure Z}
    (hΛ : Tendsto (fun i ↦ Real.toNNReal (lam i)⁻¹ • Λ i) l (𝓝 ν))
    (htight : ∃ S ∈ l, IsTightMeasureSet
      {((Real.toNNReal (lam i)⁻¹ • Λ i : FiniteMeasure Z) : Measure Z) | i ∈ S})
    {p : ι → Z → Z → ℝ} (hp : ∀ i, Measurable (Function.uncurry (p i)))
    {ψ : Z → Z → ℝ} (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) (hψ_symm : ∀ u v, ψ u v = ψ v u)
    (hp_unif : TendstoUniformly (fun i (q : Z × Z) ↦ lam i * p i q.1 q.2)
      (Function.uncurry ψ) l)
    {q₀ : Z × Z} (hq₀_ne : q₀.1 ≠ q₀.2)
    (hq₀_supp : q₀ ∈ (symmConnRefMeasure ψ ν : Measure (Z × Z)).support) :
    ¬ HasLDP l (fun i ↦ Real.toNNReal (lam i)⁻¹)
      (fun i ↦ jointBooleanNetworkLaw (lam i) (Λ i) (hp i))
      (fun q : FiniteMeasure Z × FiniteMeasure (Z × Z) ↦
        klDiv (q.1 : Measure Z) (ν : Measure Z) +
          conditionalRate (symmConnRefMeasure ψ q.1 : Measure (Z × Z))
            (q.2 : Measure (Z × Z))) := by
  intro hLDP_bad
  have hrate_eq := (hasLDP_jointBooleanNetworkLaw hlam hΛ htight hp hψ_cont hψ_bdd hψ_symm
    hp_unif).1.rate_unique hLDP_bad
  obtain ⟨U, V, hU, hV, hqU, hqV, hUV⟩ := t2_separation hq₀_ne
  have hpos : 0 < (symmConnRefMeasure ψ ν : Measure (Z × Z)) (U ×ˢ V) :=
    (Measure.mem_support_iff_forall q₀).1 hq₀_supp (U ×ˢ V) ((hU.prod hV).mem_nhds ⟨hqU, hqV⟩)
  exact unsymmRate_ne_jointSymmRate_of_disjoint_open ν ψ hU hV hUV hpos hrate_eq.symm

/-- **Source discrepancy disproof for `Theorem \label{thm:main}` (mass-$1$ restriction on
$\omega$ in `jointRate`)**: whenever `ν ≠ 0`, restricting `ω` to `ω Set.univ = 1` in `jointRate`
fails `HasLDP` for `jointBooleanNetworkLaw`. -/
theorem not_hasLDP_jointBooleanNetworkLaw_jointRate {Z : Type*}
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {lam : ι → ℝ} (hlam : Tendsto lam l atTop)
    {Λ : ι → FiniteMeasure Z} {ν : FiniteMeasure Z}
    (hΛ : Tendsto (fun i ↦ Real.toNNReal (lam i)⁻¹ • Λ i) l (𝓝 ν))
    (htight : ∃ S ∈ l, IsTightMeasureSet
      {((Real.toNNReal (lam i)⁻¹ • Λ i : FiniteMeasure Z) : Measure Z) | i ∈ S})
    (_hν : ν ≠ 0)
    {p : ι → Z → Z → ℝ} (hp : ∀ i, Measurable (Function.uncurry (p i)))
    {ψ : Z → Z → ℝ} (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_bdd : ∃ B : ℝ, ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B) (hψ_symm : ∀ u v, ψ u v = ψ v u)
    (hp_unif : TendstoUniformly (fun i (q : Z × Z) ↦ lam i * p i q.1 q.2)
      (Function.uncurry ψ) l)
    (refConn : Measure Z → Measure (Z × Z)) :
    ¬ HasLDP l (fun i ↦ Real.toNNReal (lam i)⁻¹)
      (fun i ↦ jointBooleanNetworkLaw (lam i) (Λ i) (hp i))
      (fun q : FiniteMeasure Z × FiniteMeasure (Z × Z) ↦
        jointRate (ν : Measure Z) refConn (q.1 : Measure Z) (q.2 : Measure (Z × Z))) := by
  intro hLDP_bad
  have hrate_eq := (hasLDP_jointBooleanNetworkLaw hlam hΛ htight hp hψ_cont hψ_bdd hψ_symm
    hp_unif).1.rate_unique hLDP_bad
  let c : ℝ≥0 := if ν.mass = 2⁻¹ then 3 else 2
  have hc_ne : c * ν.mass ≠ 1 := by
    dsimp only [c]; split_ifs with hm
    · rw [hm]; norm_num
    · intro h1; apply hm
      calc ν.mass = 2⁻¹ * (2 * ν.mass) := by ring
        _ = 2⁻¹ * 1 := by rw [h1]
        _ = 2⁻¹ := mul_one _
  let ω₁ : FiniteMeasure Z := c • ν
  let π₁ : FiniteMeasure (Z × Z) := symmConnRefMeasure ψ ω₁
  have hwd : (ω₁ : Measure Z) =
      (ν : Measure Z).withDensity (fun _ ↦ ENNReal.ofReal (c : ℝ)) := by
    rw [FiniteMeasure.toMeasure_smul, withDensity_const, ENNReal.ofReal_coe_nnreal]; rfl
  have hω₁_univ : (ω₁ : Measure Z) Set.univ ≠ 1 := by
    intro h1
    rw [hwd, MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_const, mul_comm, ← ν.ennreal_mass, ENNReal.ofReal_coe_nnreal,
      ← ENNReal.coe_mul, mul_comm] at h1
    exact hc_ne (ENNReal.coe_injective h1)
  have hbad_top : jointRate (ν : Measure Z) refConn (ω₁ : Measure Z) (π₁ : Measure (Z × Z)) =
    ∞ := by
    rw [jointRate_def]
    exact ite_eq_right_iff.2 fun h ↦ absurd h.1 hω₁_univ
  have hkl_lt : klDiv (ω₁ : Measure Z) (ν : Measure Z) < ∞ := by
    rw [hwd, ProbabilityTheory.klDiv_withDensity_ofReal_eq_lintegral (g := fun _ ↦ (c : ℝ)) ν
      measurable_const (fun _ ↦ c.2) (integrable_const _), lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hgood_lt : jointSymmRate ν (symmConnRefMeasure ψ) (ω₁, π₁) < ∞ := by
    rw [jointSymmRate_apply, conditionalSymmRate_of_symm
      (isSymmetricFiniteMeasure_symmConnRefMeasure ψ ω₁ hψ_cont.measurable hψ_symm),
      conditionalRate_self, add_zero]
    exact hkl_lt
  exact hgood_lt.ne ((congrFun hrate_eq (ω₁, π₁)).trans hbad_top)

/-- Explicit coverage ball $B((c, 0, 0), 1) \subseteq B(0, 10)$ in $\mathbb{R}^3$ for `|c| < 9`. -/
def unitBall3D (c : ℝ) (hc : |c| < 9) :
    CoverageBall (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10) :=
  ⟨EuclideanSpace.single 0 c, 1,
    by rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs]; linarith,
    zero_lt_one, fun y hy ↦ by
      rw [Metric.mem_ball] at hy ⊢
      have hd : dist (EuclideanSpace.single (0 : Fin 3) c) 0 = |c| := by
        rw [dist_zero_right, PiLp.norm_single, Real.norm_eq_abs]
      linarith [dist_triangle y (EuclideanSpace.single 0 c) 0]⟩

/-- **Concrete 3D joint witness (`Theorem \label{thm:main}`, `Corollary \label{cor:main}`,
convergence in probability, and source discrepancy refutation on `Metric.ball 0 10`)**:
constructs an explicit 3D spatial Boolean model on $D = B(0, 10) \subseteq \mathbb{R}^3$
exhibiting simultaneously:
1. Full `HasLDP` and `IsGoodRateFunction` for `jointSymmRate` under `Corollary \label{cor:main}`;
2. Convergence in probability of $|E|/\lambda = \frac{1}{2}\|L_2^o\|$ to a strictly positive
   limit (`main.tex:441`);
3. Failure of `HasLDP` when endpoint swap symmetry on $\pi$ is omitted (`main.tex:407, 431`). -/
theorem corMain_3d_ballTen_witness :
    let D : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 10
    let volD : ℝ := 4 / 3 * Real.pi * (10 : ℝ) ^ 3
    let q₀ : FiniteMeasure (CoverageBall D) :=
      ⟨Measure.dirac (unitBall3D 0 (by norm_num)) +
        Measure.dirac (unitBall3D 1 (by norm_num)), inferInstance⟩
    let ν : FiniteMeasure (MarkSpace 3 D) := unitBallSpatialMeasure3D.prod q₀
    let limit : ℝ :=
      8 / 9 * Real.pi ^ 2 / volD ^ 2 *
        ∫ _x, ∫ b₁ : CoverageBall D, ∫ _y, ∫ b₂ : CoverageBall D,
          b₁.radius ^ 3 * b₂.radius ^ 3 *
            (MeasureTheory.volume (b₁.toSet - b₂.toSet)).toReal
          ∂(q₀ : Measure (CoverageBall D))
          ∂(unitBallSpatialMeasure3D : Measure (EuclideanSpace ℝ (Fin 3)))
          ∂(q₀ : Measure (CoverageBall D))
          ∂(unitBallSpatialMeasure3D : Measure (EuclideanSpace ℝ (Fin 3)))
    HasLDP atTop invSpeedReal
      (fun lam : ℝ ↦ jointBooleanNetworkLaw lam
        ((Real.toNNReal (lam ^ (3 : ℝ)) • unitBallSpatialMeasure3D).prod
          (Real.toNNReal (lam ^ (-2 : ℝ)) • q₀))
        (measurable_corMainConnProb volD lam))
      (jointSymmRate ν (symmConnRefMeasure (corMainKernel volD))) ∧
    0 < limit ∧
    (∀ δ : ℝ, 0 < δ → Tendsto (fun lam : ℝ ↦ (jointBooleanNetworkLaw lam
        ((Real.toNNReal (lam ^ (3 : ℝ)) • unitBallSpatialMeasure3D).prod
          (Real.toNNReal (lam ^ (-2 : ℝ)) • q₀))
        (measurable_corMainConnProb volD lam)).real
      {q : FiniteMeasure (MarkSpace 3 D) × FiniteMeasure (MarkSpace 3 D × MarkSpace 3 D) |
        δ ≤ |2⁻¹ * (q.2.mass : ℝ) - limit|}) atTop (𝓝 0)) ∧
    ¬ HasLDP atTop invSpeedReal
      (fun lam : ℝ ↦ jointBooleanNetworkLaw lam
        ((Real.toNNReal (lam ^ (3 : ℝ)) • unitBallSpatialMeasure3D).prod
          (Real.toNNReal (lam ^ (-2 : ℝ)) • q₀))
        (measurable_corMainConnProb volD lam))
      (fun q : FiniteMeasure (MarkSpace 3 D) × FiniteMeasure (MarkSpace 3 D × MarkSpace 3 D) ↦
        klDiv (q.1 : Measure (MarkSpace 3 D)) (ν : Measure (MarkSpace 3 D)) +
          conditionalRate (symmConnRefMeasure (corMainKernel volD) q.1 :
            Measure (MarkSpace 3 D × MarkSpace 3 D))
            (q.2 : Measure (MarkSpace 3 D × MarkSpace 3 D))) := by
  intro D volD q₀ ν limit
  have hD_bdd : Bornology.IsBounded D := Metric.isBounded_ball
  have hvolD : 0 < volD := by have := Real.pi_pos; dsimp only [volD]; positivity
  have hLDP := hasLDP_corMain_3d hD_bdd hvolD unitBallSpatialMeasure3D q₀
  have hconv := fun δ (hδ : 0 < δ) ↦
    tendsto_edgePerDevice_corMain_3d_in_prob hD_bdd hvolD unitBallSpatialMeasure3D q₀ hδ
  have hc := continuous_corMainKernel (D := D) volD
  have hb : ∃ B : ℝ, ∀ u v : MarkSpace 3 D,
      0 ≤ corMainKernel volD u v ∧ corMainKernel volD u v ≤ B :=
    ⟨512 / 27 * Real.pi ^ 3 * (Metric.diam D) ^ 9 / volD ^ 2, fun u v ↦
      ⟨corMainKernel_nonneg volD u v, corMainKernel_le_of_isBounded hD_bdd volD u v⟩⟩
  let b₀ := unitBall3D 0 (by norm_num)
  let b₁ := unitBall3D 1 (by norm_num)
  let U : Set (MarkSpace 3 D) := Set.univ ×ˢ Metric.ball b₀ (1 / 2)
  let V : Set (MarkSpace 3 D) := Set.univ ×ˢ Metric.ball b₁ (1 / 2)
  have hU_open : IsOpen U := isOpen_univ.prod Metric.isOpen_ball
  have hV_open : IsOpen V := isOpen_univ.prod Metric.isOpen_ball
  have hUV_disj : Disjoint U V := by
    rw [Set.disjoint_left]; rintro ⟨x, b⟩ ⟨_, hb0⟩ ⟨_, hb1⟩
    rw [Metric.mem_ball, CoverageBall.dist_eq, CoverageBall.toProd_apply,
      CoverageBall.toProd_apply, Prod.dist_eq, max_lt_iff] at hb0 hb1
    dsimp only at hb0 hb1
    have hd : dist b₀.center b₁.center < 1 :=
      (dist_triangle_left b₀.center b₁.center b.center).trans_lt (by linarith [hb0.1, hb1.1])
    have hd1 : dist b₀.center b₁.center = 1 := by
      simp [b₀, b₁, unitBall3D, dist_zero_left]
    linarith
  have hS_pos : 0 < (symmConnRefMeasure (corMainKernel volD) ν :
      Measure (MarkSpace 3 D × MarkSpace 3 D)) (U ×ˢ V) := by
    have hrad : ∀ b : CoverageBall D, ∀ c (hc : |c| < 9),
        b ∈ Metric.ball (unitBall3D c hc) (1 / 2) → 1 / 2 < b.radius := fun b c hc hb ↦ by
      rw [Metric.mem_ball, CoverageBall.dist_eq, CoverageBall.toProd_apply,
        CoverageBall.toProd_apply, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hb
      have hr : (unitBall3D c hc).radius = 1 := rfl
      linarith [(abs_sub_lt_iff.1 hb.2).2]
    let c₀ : ℝ := 64 / 27 * Real.pi ^ 3 * (1 / 2 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ 3 *
      (1 / 2 + 1 / 2 : ℝ) ^ 3 / volD ^ 2
    have hc₀_pos : 0 < c₀ := by have := Real.pi_pos; positivity
    have hker_ge : ∀ p ∈ U ×ˢ V,
        ENNReal.ofReal c₀ ≤ ENNReal.ofReal (corMainKernel volD p.1 p.2) := by
      rintro ⟨⟨x, bx⟩, ⟨y, by_⟩⟩ ⟨⟨_, hbx⟩, ⟨_, hby⟩⟩
      refine ENNReal.ofReal_le_ofReal ?_
      have hrx := hrad bx 0 (by norm_num) hbx
      have hry := hrad by_ 1 (by norm_num) hby
      have := Real.pi_pos
      rw [corMainKernel_fin_three_eq]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg volD)
      gcongr
    rw [symmConnRefMeasure_toMeasure _ _ hb,
      MeasureTheory.withDensity_apply _ (hU_open.prod hV_open).measurableSet,
      FiniteMeasure.toMeasure_prod]
    refine lt_of_lt_of_le ?_ (setLIntegral_mono' (hU_open.prod hV_open).measurableSet hker_ge)
    rw [setLIntegral_const, Measure.prod_prod]
    have hq0_eq : (q₀ : Measure (CoverageBall D)) = Measure.dirac b₀ + Measure.dirac b₁ := rfl
    have hνU : 0 < (ν : Measure (MarkSpace 3 D)) U := by
      rw [FiniteMeasure.toMeasure_prod, Measure.prod_prod]
      have h1 : 0 < (unitBallSpatialMeasure3D : Measure (EuclideanSpace ℝ (Fin 3))) Set.univ := by
        rw [unitBallSpatialMeasure3D_toMeasure, Measure.restrict_apply_univ,
          volume_ball_fin_three_eq 0 zero_le_one]
        have := Real.pi_pos; exact ENNReal.ofReal_pos.2 (by positivity)
      have h2 : (1 : ℝ≥0∞) ≤ (q₀ : Measure (CoverageBall D)) (Metric.ball b₀ (1 / 2)) := by
        rw [hq0_eq]
        simp
      exact ENNReal.mul_pos h1.ne' (zero_lt_one.trans_le h2).ne'
    have hνV : 0 < (ν : Measure (MarkSpace 3 D)) V := by
      rw [FiniteMeasure.toMeasure_prod, Measure.prod_prod]
      have h1 : 0 < (unitBallSpatialMeasure3D : Measure (EuclideanSpace ℝ (Fin 3))) Set.univ := by
        rw [unitBallSpatialMeasure3D_toMeasure, Measure.restrict_apply_univ,
          volume_ball_fin_three_eq 0 zero_le_one]
        have := Real.pi_pos; exact ENNReal.ofReal_pos.2 (by positivity)
      have h2 : (1 : ℝ≥0∞) ≤ (q₀ : Measure (CoverageBall D)) (Metric.ball b₁ (1 / 2)) := by
        rw [hq0_eq]
        simp
      exact ENNReal.mul_pos h1.ne' (zero_lt_one.trans_le h2).ne'
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hc₀_pos).ne' (ENNReal.mul_pos hνU.ne' hνV.ne').ne'
  have hlimit_pos : 0 < limit := by
    have hmass_eq : 2⁻¹ * ((symmConnRefMeasure (corMainKernel volD) ν).mass : ℝ) = limit := by
      rw [symmConnRefMeasure_mass_eq_integral ν hc.measurable hb]
      exact half_integral_corMainKernel_eq hD_bdd volD unitBallSpatialMeasure3D q₀
    rw [← hmass_eq]
    refine mul_pos (by positivity) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ?_))
    rw [FiniteMeasure.mass_ne_zero_iff]
    intro h0
    have huniv : (symmConnRefMeasure (corMainKernel volD) ν :
        Measure (MarkSpace 3 D × MarkSpace 3 D)) Set.univ = 0 := by simp [h0]
    exact hS_pos.ne' (le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq huniv) bot_le)
  refine ⟨hLDP, hlimit_pos, hconv, fun hLDP_bad ↦ ?_⟩
  exact unsymmRate_ne_jointSymmRate_of_disjoint_open ν (corMainKernel volD)
    hU_open hV_open hUV_disj hS_pos (hLDP.rate_unique hLDP_bad).symm

end DisproofsAndWitnesses

end Papers.arxiv_2108_11820
