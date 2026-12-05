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
public import PaperLib.Probability.LargeDeviations.PoissonSanov
public import PaperLib.Probability.LargeDeviations.InverseContraction
public import Papers.arxiv_2108_11820.Model
public import Papers.arxiv_2108_11820.EmpiricalMarkLDP
public import Papers.arxiv_2108_11820.ConditionalAndJoint

import all Papers.arxiv_2108_11820.Model

/-!
# Joint Exponential Tightness and Edge-Count Tail Disproofs

Formalization of `Lemma \label{lem:expoTighT}` (Section 5 of `arXiv:2108.11820`) and formal
refutations of the sign-reversed Chernoff lower-tail inequalities claimed in its proof
(`main.tex:710-733`; errata at `718, 726, 730`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- Second-marginal disintegration and joint exponential tightness of `jointBooleanNetworkLaw` and
  `jointBooleanSampleLaw` on general Polish Borel spaces and on `MarkSpace d D` (with a concrete
  3D `Metric.ball 0 10` witness).
- Refutations (`tendsto_poisson_edgeCount_le_sq_prob_one`,
  `not_poisson_edgeCount_le_sq_prob_le_exp_neg_sq`,
  `tendsto_jointBooleanNetworkLaw_edgeMass_le_prob_one`,
  `not_jointBooleanNetworkLaw_edgeMass_le_exp_neg_sq`) showing
  $\mathbb{P}(\binom{N}{2} \le \lambda^2 s / 2) \to 1$ and
  $\mathbb{P}(L_2^o(Z \times Z) \le \lambda s) \to 1$ for every $s > 1$.
-/

public section

noncomputable section

open TauCeti.Probability MeasureTheory Filter Topology Set Function ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_11820

/-! ### 1. Second-marginal disintegration and joint-sample reduction -/

section Disintegration

section DisintegrationBase

variable {Z : Type*} [MeasurableSpace Z]

private lemma nonempty_of_finiteMeasure_ne_zero' {Λ : FiniteMeasure Z} (hΛ : Λ ≠ 0) :
    Nonempty Z := by
  by_contra h; have _ := not_nonempty_iff.mp h
  exact hΛ (FiniteMeasure.eq_of_forall_toMeasure_apply_eq _ _ fun s _ ↦ by
    rw [Set.eq_empty_of_isEmpty s]; simp)

private lemma jointBooleanNetworkLaw_zero (lam : ℝ)
    {p : Z → Z → ℝ} (hp : Measurable (Function.uncurry p)) :
    jointBooleanNetworkLaw lam (0 : FiniteMeasure Z) hp = Measure.dirac (0, 0) := by
  change (let _ := Classical.propDecidable ((0 : FiniteMeasure Z) = 0);
    if hΛ : (0 : FiniteMeasure Z) = 0 then Measure.dirac (0, 0)
    else have _ := nonempty_of_finiteMeasure_ne_zero' hΛ
      jointBooleanSampleLaw lam (0 : FiniteMeasure Z).mass
        ((0 : FiniteMeasure Z).normalize : Measure Z) hp) = Measure.dirac (0, 0)
  dsimp only; split_ifs with h' <;> first | rfl | exact absurd rfl h'

private lemma jointBooleanNetworkLaw_ne_zero (lam : ℝ) {Λ : FiniteMeasure Z} (hΛ : Λ ≠ 0)
    [Nonempty Z] {p : Z → Z → ℝ} (hp : Measurable (Function.uncurry p)) :
    jointBooleanNetworkLaw lam Λ hp =
      jointBooleanSampleLaw lam Λ.mass (Λ.normalize : Measure Z) hp := by
  change (let _ := Classical.propDecidable (Λ = 0);
    if hΛ' : Λ = 0 then Measure.dirac (0, 0)
    else have _ := nonempty_of_finiteMeasure_ne_zero' hΛ'
      jointBooleanSampleLaw lam Λ.mass (Λ.normalize : Measure Z) hp) = _
  dsimp only; split_ifs with h' <;> first | exact absurd h' hΛ | rfl

private lemma empiricalMarkFiniteMeasure_zero_mid (lam : ℝ) (z : ℕ → Z) :
    empiricalMarkFiniteMeasure lam 0 z = 0 :=
  FiniteMeasure.toMeasure_injective (by simp [empiricalMarkFiniteMeasure_toMeasure])

/-- Unconditional identification of `jointBooleanSampleLaw` with `jointBooleanNetworkLaw` at
intensity `r • Q.toProbabilityMeasure.toFiniteMeasure` (including `r = 0`). -/
theorem jointBooleanSampleLaw_eq_jointBooleanNetworkLaw (lam : ℝ) (r : ℝ≥0) (Q : Measure Z)
    [IsProbabilityMeasure Q] {p : Z → Z → ℝ} (hp : Measurable (Function.uncurry p)) :
    jointBooleanSampleLaw lam r Q hp =
      jointBooleanNetworkLaw lam (r • Q.toProbabilityMeasure.toFiniteMeasure) hp := by
  set Λ : FiniteMeasure Z := r • Q.toProbabilityMeasure.toFiniteMeasure
  have hΛ_coe : (Λ : Measure Z) = r • Q := by simp [Λ, FiniteMeasure.toMeasure_smul]
  have hmass : Λ.mass = r := ENNReal.coe_injective <| by
    rw [Λ.ennreal_mass, hΛ_coe, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
  rcases eq_or_ne r 0 with rfl | hr
  · rw [show Λ = 0 by simp [Λ], jointBooleanNetworkLaw_zero]; ext S hS
    let f : ℕ × (ℕ → Z) → FiniteMeasure Z := fun cfg ↦ empiricalMarkFiniteMeasure lam cfg.1 cfg.2
    have hmap : Measurable (Prod.map f (@id (FiniteMeasure (Z × Z)))) :=
      (measurable_empiricalMarkFiniteMeasure lam).prodMap measurable_id
    have hT : MeasurableSet (Prod.map f id ⁻¹' S) := hS.preimage hmap
    have hK := (condConnectivityKernel lam hp).measurable_kernel_prodMk_left hT
    rw [jointBooleanSampleLaw_def, Measure.map_apply hmap hS, Measure.compProd_apply hT,
      poissonConfigSampleLaw_eq_poissonTupleSampleLaw, poissonTupleSampleLaw_def,
      poissonMeasure_zero, MeasureTheory.lintegral_prod _ hK.aemeasurable, lintegral_dirac]
    have hconst : (fun z : ℕ → Z ↦
        (condConnectivityKernel lam hp (0, z)) (Prod.mk (0, z) ⁻¹' (Prod.map f id ⁻¹' S))) =
        fun _ ↦ Set.indicator S 1 ((0 : FiniteMeasure Z), (0 : FiniteMeasure (Z × Z))) := by
      ext z; classical
      rw [condConnectivityKernel_apply, condConnectivityLaw_zero,
        show Prod.mk (0, z) ⁻¹' (Prod.map f id ⁻¹' S) = Prod.mk (0 : FiniteMeasure Z) ⁻¹' S by
          ext nu; simp [f, empiricalMarkFiniteMeasure_zero_mid],
        Measure.dirac_apply' _ (hS.preimage measurable_prodMk_left)]
      simp only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply]
    rw [hconst, lintegral_const, measure_univ, mul_one, Measure.dirac_apply' _ hS]
  · have hΛ : Λ ≠ 0 := fun h ↦ hr (by simpa [h] using hmass.symm)
    have _ : Nonempty Z := nonempty_of_finiteMeasure_ne_zero' hΛ
    rw [jointBooleanNetworkLaw_ne_zero lam hΛ hp, hmass, show (Λ.normalize : Measure Z) = Q by
      rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero Λ hΛ, hΛ_coe, hmass, smul_smul,
        inv_mul_cancel₀ hr, one_smul]]

end DisintegrationBase

/-- Disintegration bound for the second marginal `(jointBooleanSampleLaw lam r Q hp).map Prod.snd`
outside a compact set `K₂` in terms of `K_markᶜ` and a uniform `condConnectivityLaw` tail `c`. -/
theorem snd_jointBooleanSampleLaw_compl_le {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {lam : ℝ} {p : Z → Z → ℝ}
    (hp : Measurable (Function.uncurry p))
    {K_mark : Set (FiniteMeasure Z)} (hK_mark : IsCompact K_mark)
    {K₂ : Set (FiniteMeasure (Z × Z))} (hK₂ : IsCompact K₂) (c : ℝ≥0∞)
    (hK₂_bound : ∀ {k : ℕ} {z : ℕ → Z},
      empiricalMarkFiniteMeasure lam k z ∈ K_mark → condConnectivityLaw lam p k z K₂ᶜ ≤ c)
    (r : ℝ≥0) (Q : Measure Z) [IsProbabilityMeasure Q] :
    (jointBooleanSampleLaw lam r Q hp).map Prod.snd K₂ᶜ ≤
      ((poissonConfigSampleLaw r Q).map
        (fun cfg : ℕ × (ℕ → Z) ↦ empiricalMarkFiniteMeasure lam cfg.1 cfg.2)) K_markᶜ + c := by
  let f : ℕ × (ℕ → Z) → FiniteMeasure Z := fun cfg ↦ empiricalMarkFiniteMeasure lam cfg.1 cfg.2
  have hK₂m : MeasurableSet K₂ᶜ := hK₂.isClosed.isOpen_compl.measurableSet
  have hKmm : MeasurableSet K_markᶜ := hK_mark.isClosed.isOpen_compl.measurableSet
  rw [jointBooleanSampleLaw_def,
    Measure.map_map measurable_snd
      ((measurable_empiricalMarkFiniteMeasure lam).prodMap measurable_id),
    show (@Prod.snd (FiniteMeasure Z) (FiniteMeasure (Z × Z))) ∘
      Prod.map f (@id (FiniteMeasure (Z × Z))) = Prod.snd from rfl,
    Measure.map_apply measurable_snd hK₂m,
    show (@Prod.snd (ℕ × (ℕ → Z)) (FiniteMeasure (Z × Z))) ⁻¹' K₂ᶜ = Set.univ ×ˢ K₂ᶜ by
      ext x; simp,
    Measure.compProd_apply_prod MeasurableSet.univ hK₂m, setLIntegral_univ]
  let E₁c : Set (ℕ × (ℕ → Z)) := f ⁻¹' K_markᶜ
  have hE₁c : MeasurableSet E₁c := hKmm.preimage (measurable_empiricalMarkFiniteMeasure lam)
  calc ∫⁻ cfg, condConnectivityKernel lam hp cfg K₂ᶜ ∂(poissonConfigSampleLaw r Q)
      ≤ ∫⁻ cfg, (E₁c.indicator (fun _ ↦ (1 : ℝ≥0∞)) cfg + c) ∂(poissonConfigSampleLaw r Q) := by
        refine lintegral_mono fun cfg ↦ ?_; rw [condConnectivityKernel_apply]
        by_cases hmem : cfg ∈ E₁c
        · rw [Set.indicator_of_mem hmem]; exact prob_le_one.trans le_self_add
        · rw [Set.indicator_of_notMem hmem, zero_add]
          exact hK₂_bound (by simpa [E₁c, Set.mem_preimage] using hmem)
    _ = (∫⁻ cfg, E₁c.indicator (fun _ ↦ (1 : ℝ≥0∞)) cfg ∂(poissonConfigSampleLaw r Q)) +
          ∫⁻ _, c ∂(poissonConfigSampleLaw r Q) :=
        lintegral_add_left (measurable_const.indicator hE₁c) _
    _ = (poissonConfigSampleLaw r Q).map f K_markᶜ + c := by
        dsimp only [E₁c]
        rw [lintegral_indicator hE₁c, setLIntegral_const, one_mul,
          Measure.map_apply (measurable_empiricalMarkFiniteMeasure lam) hKmm,
          lintegral_const, measure_univ, mul_one]

end Disintegration

/-! ### 2. Second-marginal and joint exponential tightness (Lemma `\label{lem:expoTighT}`) -/

section ExponentialTightness

private lemma isTightMeasureSet_of_continuousOn_tendsto {E : Type*} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E] {σ : ℝ → FiniteMeasure E}
    {ν : FiniteMeasure E} (hσ : Tendsto σ atTop (𝓝 ν)) {M : ℝ}
    (hcont : ContinuousOn σ (Ici M)) :
    IsTightMeasureSet {((σ v : FiniteMeasure E) : Measure E) | v ∈ Ici M} := by
  let γ : ℝ → FiniteMeasure E := fun t ↦ if t ≤ 0 then ν else σ (M + t⁻¹ - 1)
  have hγ : ContinuousOn γ (Icc 0 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have htop : Tendsto (fun s : ℝ ↦ M + s⁻¹ - 1) (𝓝[>] 0) atTop :=
        tendsto_atTop_add_const_right _ (-1)
          (tendsto_atTop_add_const_left _ M tendsto_inv_nhdsGT_zero)
      have hIoi : Tendsto γ (𝓝[>] 0) (𝓝 ν) := (hσ.comp htop).congr'
        (eventually_nhdsWithin_of_forall fun s hs ↦ by
          dsimp only [γ, Function.comp_apply]
          exact (ite_eq_right_iff.2 fun h ↦ absurd hs h.not_gt).symm)
      have hsub : 𝓝[Icc 0 1] (0 : ℝ) ≤ pure 0 ⊔ 𝓝[>] (0 : ℝ) := by
        rw [← nhdsWithin_insert]; exact nhdsWithin_mono 0 fun s hs ↦ hs.1.eq_or_lt.imp Eq.symm id
      rw [ContinuousWithinAt, show γ 0 = ν by simp [γ]]
      exact ((by simpa [γ] using tendsto_pure_nhds γ 0 : Tendsto γ (pure 0) (𝓝 ν)).sup hIoi
        ).mono_left hsub
    · have hIoc : Ioc 0 1 ∈ 𝓝[Icc 0 1] t := Filter.mem_of_superset
        (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht_pos)) self_mem_nhdsWithin)
        fun s hs ↦ ⟨hs.1, hs.2.2⟩
      have hmem : MapsTo (fun s : ℝ ↦ M + s⁻¹ - 1) (Ioc 0 1) (Ici M) := fun s hs ↦
        mem_Ici.2 (by linarith [(one_le_inv₀ hs.1).2 hs.2])
      exact ((ContinuousWithinAt.comp (g := σ) (f := fun s : ℝ ↦ M + s⁻¹ - 1)
          (hcont _ (hmem ⟨ht_pos, ht.2⟩))
          ((continuousAt_const.add (continuousAt_inv₀ ht_pos.ne')).sub
            continuousAt_const).continuousWithinAt hmem).congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun s hs ↦ by
            dsimp only [γ, Function.comp_apply]
            exact ite_eq_right_iff.2 fun h ↦ absurd hs.1 h.not_gt)
          (by dsimp only [γ]; rw [ite_eq_right_iff.2 fun h ↦ absurd ht_pos h.not_gt]; rfl)
        ).mono_of_mem_nhdsWithin hIoc
  have hK : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hγ
  have hsub : σ '' Ici M ⊆ γ '' Icc 0 1 := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨(v - M + 1)⁻¹, ⟨inv_nonneg.2 (by linarith [mem_Ici.1 hv]),
      inv_le_one_of_one_le₀ (by linarith [mem_Ici.1 hv])⟩, ?_⟩
    simp only [γ, (inv_pos.2 (by linarith [mem_Ici.1 hv] : 0 < v - M + 1)).not_ge, ↓reduceIte,
      inv_inv]; congr 1; ring
  exact (isTightMeasureSet_of_isCompact_closure_finiteMeasure
    (hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed))).subset
    fun _ ⟨v, hv, hEq⟩ ↦ ⟨σ v, ⟨v, hv, rfl⟩, hEq⟩

section GeneralPolish

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- **Second-marginal exponential tightness (`Lemma \label{lem:expoTighT}`)**: on any Polish Borel
space `Z`, if `lam i → ∞`, `lam i⁻¹ • Λ i → ν` tightly, and `lam i * clamp01 (p i u v)` is
eventually uniformly bounded above, then `(jointBooleanNetworkLaw (lam i) (Λ i) (hp i)).map
Prod.snd` is exponentially tight at inverse speed `Real.toNNReal (lam i)⁻¹`. -/
theorem isExponentiallyTight_snd_jointBooleanNetworkLaw {ι : Type*} {l : Filter ι}
    {lam : ι → ℝ} (hlam : Tendsto lam l atTop) {Λ : ι → FiniteMeasure Z} {ν : FiniteMeasure Z}
    (hΛ : Tendsto (fun i ↦ Real.toNNReal (lam i)⁻¹ • Λ i) l (𝓝 ν))
    (htight : ∃ S ∈ l, IsTightMeasureSet
      {((Real.toNNReal (lam i)⁻¹ • Λ i : FiniteMeasure Z) : Measure Z) | i ∈ S})
    {p : ι → Z → Z → ℝ} (hp : ∀ i, Measurable (Function.uncurry (p i)))
    (hp_bdd : ∃ B : ℝ, ∀ᶠ i in l, ∀ u v, lam i * clamp01 (p i u v) ≤ B) :
    IsExponentiallyTight l (fun i ↦ Real.toNNReal (lam i)⁻¹)
      (fun i ↦ (jointBooleanNetworkLaw (lam i) (Λ i) (hp i)).map Prod.snd) := by
  let ε : ι → ℝ≥0 := fun i ↦ Real.toNNReal (lam i)⁻¹
  have hε_zero : Tendsto ε l (𝓝 0) := by
    simp_rw [ε, toNNReal_inv_eq_invSpeedReal]; exact tendsto_invSpeedReal_zero.comp hlam
  have hε_pos : ∀ᶠ i in l, 0 < ε i := by
    simp_rw [ε, toNNReal_inv_eq_invSpeedReal]; exact hlam.eventually eventually_invSpeedReal_pos
  have hmark_tight := isExponentiallyTight_poissonEmpiricalLaw hε_zero hε_pos hΛ htight
  rw [isExponentiallyTight_def] at hmark_tight ⊢; intro M
  obtain ⟨K_mark, hK_mark, hK_mark_lim⟩ := hmark_tight M
  obtain ⟨B₀, hB₀⟩ := hp_bdd
  set L : ℝ := (M : ℝ) + 1
  obtain ⟨K₂, hK₂, hK₂_bound⟩ := exists_isCompact_condConnectivityLaw_compl_le_of_isCompact
    (Z := Z) (le_max_right B₀ 0) hK_mark L
  refine ⟨insert (0 : FiniteMeasure (Z × Z)) K₂, hK₂.insert 0, ?_⟩
  let a : ι → ℝ≥0∞ := fun i ↦ poissonEmpiricalLaw (ε i) (Λ i) K_markᶜ
  let b : ι → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (Real.exp (-lam i * L))
  have hev_le : ∀ᶠ i in l, (jointBooleanNetworkLaw (lam i) (Λ i) (hp i)).map Prod.snd
      (insert (0 : FiniteMeasure (Z × Z)) K₂)ᶜ ≤ a i + b i := by
    filter_upwards [hlam.eventually_ge_atTop 1,
      hB₀.mono fun i hi u v ↦ (hi u v).trans (le_max_left B₀ 0)] with i hlam1 hi_Bp
    rcases eq_or_ne (Λ i) 0 with hΛ0 | hΛ_ne
    · rw [hΛ0, jointBooleanNetworkLaw_zero, Measure.map_dirac' measurable_snd,
        Measure.dirac_apply' _ (hK₂.insert 0).isClosed.isOpen_compl.measurableSet,
        Set.indicator_of_notMem (not_not.2 (Set.mem_insert 0 K₂))]
      exact zero_le
    · have _ : Nonempty Z := nonempty_of_finiteMeasure_ne_zero' hΛ_ne
      rw [jointBooleanNetworkLaw_ne_zero (lam i) hΛ_ne (hp i)]
      refine (measure_mono (Set.compl_subset_compl.2 (Set.subset_insert 0 K₂))).trans
        ((snd_jointBooleanSampleLaw_compl_le (hp i) hK_mark hK₂
          (ENNReal.ofReal (Real.exp (-lam i * L))) (fun hmem ↦ hK₂_bound hlam1 hi_Bp hmem)
          (Λ i).mass ((Λ i).normalize : Measure Z)).trans_eq ?_)
      rw [map_empiricalMarkFiniteMeasure_poissonConfigSampleLaw, show (Λ i).mass •
          ((Λ i).normalize : Measure Z).toProbabilityMeasure.toFiniteMeasure = Λ i from
        FiniteMeasure.toMeasure_injective <| by
          simp [FiniteMeasure.toMeasure_smul,
            FiniteMeasure.toMeasure_normalize_eq_of_ne_zero _ hΛ_ne, smul_smul,
            mul_inv_cancel₀ ((Λ i).mass_ne_zero_iff.2 hΛ_ne)]]
  have hb_lim : limsup (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (b i)) l ≤ ((-L : ℝ) : EReal) :=
    limsup_mul_ennrealLog_le_of_eventually_le_exp hε_pos <|
      (hlam.eventually_gt_atTop 0).mono fun i hi_pos ↦ le_of_eq <| by
        dsimp only [b, ε]; congr 2; rw [Real.coe_toNNReal _ (inv_nonneg.2 hi_pos.le)]
        field_simp [hi_pos.ne']
  refine lt_of_le_of_lt ((limsup_le_limsup (hev_le.mono fun i hi ↦ mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone hi) (by exact_mod_cast (ε i).2))).trans_eq
      (limsup_mul_log_add hε_zero a b)) (max_lt hK_mark_lim (hb_lim.trans_lt
    (by rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]; dsimp [L]; linarith)))

/-- **Joint exponential tightness of `(L₁ᵒ, L₂ᵒ)` (`Lemma \label{lem:expoTighT}`, general filter
version)**: on any Polish Borel space `Z`, under `lam i → ∞`, tight convergence
`lam i⁻¹ • Λ i → ν`, and an eventual uniform bound on `lam i * clamp01 (p i u v)`, the joint law
`jointBooleanNetworkLaw (lam i) (Λ i) (hp i)` is exponentially tight on
`FiniteMeasure Z × FiniteMeasure (Z × Z)`. -/
theorem isExponentiallyTight_jointBooleanNetworkLaw {ι : Type*} {l : Filter ι} {lam : ι → ℝ}
    (hlam : Tendsto lam l atTop) {Λ : ι → FiniteMeasure Z} {ν : FiniteMeasure Z}
    (hΛ : Tendsto (fun i ↦ Real.toNNReal (lam i)⁻¹ • Λ i) l (𝓝 ν))
    (htight : ∃ S ∈ l, IsTightMeasureSet
      {((Real.toNNReal (lam i)⁻¹ • Λ i : FiniteMeasure Z) : Measure Z) | i ∈ S})
    {p : ι → Z → Z → ℝ} (hp : ∀ i, Measurable (Function.uncurry (p i)))
    (hp_bdd : ∃ B : ℝ, ∀ᶠ i in l, ∀ u v, lam i * clamp01 (p i u v) ≤ B) :
    IsExponentiallyTight l (fun i ↦ Real.toNNReal (lam i)⁻¹)
      (fun i ↦ jointBooleanNetworkLaw (lam i) (Λ i) (hp i)) := by
  have hε0 : Tendsto (fun i ↦ Real.toNNReal (lam i)⁻¹) l (𝓝 0) := by
    simp_rw [toNNReal_inv_eq_invSpeedReal]; exact tendsto_invSpeedReal_zero.comp hlam
  have hεp : ∀ᶠ i in l, 0 < Real.toNNReal (lam i)⁻¹ := by
    simp_rw [toNNReal_inv_eq_invSpeedReal]; exact hlam.eventually eventually_invSpeedReal_pos
  refine ProbabilityTheory.isExponentiallyTight_of_fst_of_snd hε0 ?_
    (isExponentiallyTight_snd_jointBooleanNetworkLaw hlam hΛ htight hp hp_bdd)
  rw [show (fun i ↦ (jointBooleanNetworkLaw (lam i) (Λ i) (hp i)).map Prod.fst) =
      fun i ↦ poissonEmpiricalLaw (Real.toNNReal (lam i)⁻¹) (Λ i) from funext fun i ↦ by
    rw [← Measure.fst, fst_jointBooleanNetworkLaw_eq_poissonEmpiricalLaw]]
  exact isExponentiallyTight_poissonEmpiricalLaw hε0 hεp hΛ htight

/-- **Joint exponential tightness for `jointBooleanSampleLaw` (`Lemma \label{lem:expoTighT}`,
`(r, Q)` sample parameterization)**. -/
theorem isExponentiallyTight_jointBooleanSampleLaw {ι : Type*} {l : Filter ι} {lam : ι → ℝ}
    (hlam : Tendsto lam l atTop) {r : ι → ℝ≥0} {Q : ι → Measure Z}
    [∀ i, IsProbabilityMeasure (Q i)] {ν : FiniteMeasure Z}
    (hΛ : Tendsto (fun i ↦
      Real.toNNReal (lam i)⁻¹ • (r i • (Q i).toProbabilityMeasure.toFiniteMeasure)) l (𝓝 ν))
    (htight : ∃ S ∈ l, IsTightMeasureSet
      {((Real.toNNReal (lam i)⁻¹ •
        (r i • (Q i).toProbabilityMeasure.toFiniteMeasure) : FiniteMeasure Z) :
        Measure Z) | i ∈ S})
    {p : ι → Z → Z → ℝ} (hp : ∀ i, Measurable (Function.uncurry (p i)))
    (hp_bdd : ∃ B : ℝ, ∀ᶠ i in l, ∀ u v, lam i * clamp01 (p i u v) ≤ B) :
    IsExponentiallyTight l (fun i ↦ Real.toNNReal (lam i)⁻¹)
      (fun i ↦ jointBooleanSampleLaw (lam i) (r i) (Q i) (hp i)) := by
  simp_rw [jointBooleanSampleLaw_eq_jointBooleanNetworkLaw]
  exact isExponentiallyTight_jointBooleanNetworkLaw hlam hΛ htight hp hp_bdd

/-- **Joint exponential tightness under uniform critical kernel scaling**: uniform convergence of
`lam i * p i` to a bounded nonnegative kernel `ψ` supplies the uniform `B_p` bound for
`isExponentiallyTight_jointBooleanNetworkLaw`. -/
theorem isExponentiallyTight_jointBooleanNetworkLaw_of_tendstoUniformly {ι : Type*} {l : Filter ι}
    {lam : ι → ℝ} (hlam : Tendsto lam l atTop) {Λ : ι → FiniteMeasure Z} {ν : FiniteMeasure Z}
    (hΛ : Tendsto (fun i ↦ Real.toNNReal (lam i)⁻¹ • Λ i) l (𝓝 ν))
    (htight : ∃ S ∈ l, IsTightMeasureSet
      {((Real.toNNReal (lam i)⁻¹ • Λ i : FiniteMeasure Z) : Measure Z) | i ∈ S})
    {p : ι → Z → Z → ℝ} (hp : ∀ i, Measurable (Function.uncurry (p i)))
    {ψ : Z → Z → ℝ} {B : ℝ} (hψ_bdd : ∀ u v, 0 ≤ ψ u v ∧ ψ u v ≤ B)
    (hp_unif : TendstoUniformly (fun i (q : Z × Z) ↦ lam i * p i q.1 q.2)
      (Function.uncurry ψ) l) :
    IsExponentiallyTight l (fun i ↦ Real.toNNReal (lam i)⁻¹)
      (fun i ↦ jointBooleanNetworkLaw (lam i) (Λ i) (hp i)) := by
  refine isExponentiallyTight_jointBooleanNetworkLaw hlam hΛ htight hp ⟨max B 0 + 1, ?_⟩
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

/-- **Joint exponential tightness (sequential `ℕ`-indexed version)**: uniform tightness of
`Real.toNNReal (lam n)⁻¹ • Λ n` follows automatically from weak convergence. -/
theorem isExponentiallyTight_jointBooleanNetworkLaw_nat {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop atTop) {Λ : ℕ → FiniteMeasure Z} {ν : FiniteMeasure Z}
    (hΛ : Tendsto (fun n ↦ Real.toNNReal (lam n)⁻¹ • Λ n) atTop (𝓝 ν))
    {p : ℕ → Z → Z → ℝ} (hp : ∀ n, Measurable (Function.uncurry (p n)))
    (hp_bdd : ∃ B : ℝ, ∀ᶠ n in atTop, ∀ u v, lam n * clamp01 (p n u v) ≤ B) :
    IsExponentiallyTight atTop (fun n ↦ Real.toNNReal (lam n)⁻¹)
      (fun n ↦ jointBooleanNetworkLaw (lam n) (Λ n) (hp n)) := by
  refine isExponentiallyTight_jointBooleanNetworkLaw hlam hΛ ⟨univ, univ_mem, ?_⟩ hp hp_bdd
  refine (isTightMeasureSet_of_isCompact_closure_finiteMeasure (by
    rw [hΛ.isCompact_insert_range.isClosed.closure_eq]; exact hΛ.isCompact_insert_range)).subset ?_
  rintro _ ⟨n, _, hEq⟩; exact ⟨Real.toNNReal (lam n)⁻¹ • Λ n, Or.inr ⟨n, rfl⟩, hEq⟩

/-- **Joint exponential tightness (continuous-parameter `ℝ`-indexed version)**: `ContinuousOn` of
`lam ↦ invSpeedReal lam • Λ lam` on `[M, ∞)` and weak convergence imply uniform tightness and
hence joint exponential tightness at speed `invSpeedReal`. -/
theorem isExponentiallyTight_jointBooleanNetworkLaw_real_of_continuousOn
    {Λ : ℝ → FiniteMeasure Z} {ν : FiniteMeasure Z}
    (hΛ : Tendsto (fun lam : ℝ ↦ invSpeedReal lam • Λ lam) atTop (𝓝 ν))
    {M : ℝ} (hcont : ContinuousOn (fun lam : ℝ ↦ invSpeedReal lam • Λ lam) (Ici M))
    {p : ℝ → Z → Z → ℝ} (hp : ∀ lam : ℝ, Measurable (Function.uncurry (p lam)))
    (hp_bdd : ∃ B : ℝ, ∀ᶠ lam : ℝ in atTop, ∀ u v, lam * clamp01 (p lam u v) ≤ B) :
    IsExponentiallyTight atTop invSpeedReal
      (fun lam : ℝ ↦ jointBooleanNetworkLaw lam (Λ lam) (hp lam)) := by
  have hsp : invSpeedReal = fun lam : ℝ ↦ Real.toNNReal lam⁻¹ :=
    funext fun lam ↦ (toNNReal_inv_eq_invSpeedReal lam).symm
  rw [hsp] at hΛ hcont ⊢
  exact isExponentiallyTight_jointBooleanNetworkLaw (lam := id) tendsto_id hΛ
    ⟨Ici M, Ici_mem_atTop M, isTightMeasureSet_of_continuousOn_tendsto hΛ hcont⟩ hp hp_bdd

end GeneralPolish

end ExponentialTightness

/-! ### 3. `MarkSpace d D` critical-scaling exponential tightness -/

section MarkSpaceTightness

private lemma invSpeedReal_smul_prod_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {v : ℝ} (hv : 0 < v) (μ : FiniteMeasure α) (ν : FiniteMeasure β) :
    Real.toNNReal v⁻¹ • (μ.prod ν) =
      (Real.toNNReal (v ^ (-3 : ℝ)) • μ).prod (Real.toNNReal (v ^ (2 : ℝ)) • ν) := by
  have hsmul : ∀ (a b : ℝ≥0), (a • μ).prod (b • ν) = (a * b) • (μ.prod ν) := fun a b ↦
    FiniteMeasure.toMeasure_injective <| by
      rw [FiniteMeasure.toMeasure_prod, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_smul,
        FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_prod, Measure.prod_smul_left,
        Measure.prod_smul_right, smul_smul]
  rw [hsmul, ← Real.toNNReal_mul (by positivity), ← Real.rpow_add hv,
    show (-3 : ℝ) + 2 = -1 by norm_num, Real.rpow_neg_one]

private lemma isTightMeasureSet_prod_of_tendsto {α β ι : Type*} {l : Filter ι}
    [TopologicalSpace α] [TopologicalSpace β] [MeasurableSpace α] [MeasurableSpace β]
    [OpensMeasurableSpace α] [OpensMeasurableSpace β]
    {a : ι → FiniteMeasure α} {b : ι → FiniteMeasure β} {μ : FiniteMeasure α}
    {ν : FiniteMeasure β} (ha : Tendsto a l (𝓝 μ)) (hb : Tendsto b l (𝓝 ν))
    (hta : ∃ S₁ ∈ l, IsTightMeasureSet {((a i : FiniteMeasure α) : Measure α) | i ∈ S₁})
    (htb : ∃ S₂ ∈ l, IsTightMeasureSet {((b i : FiniteMeasure β) : Measure β) | i ∈ S₂}) :
    ∃ S ∈ l, IsTightMeasureSet
      {(((a i).prod (b i) : FiniteMeasure (α × β)) : Measure (α × β)) | i ∈ S} := by
  obtain ⟨S₁, hS₁, htight₁⟩ := hta; obtain ⟨S₂, hS₂, htight₂⟩ := htb
  let M₁ : ℝ≥0 := μ.mass + 1; let M₂ : ℝ≥0 := ν.mass + 1
  have hM₁ : (0 : ℝ≥0∞) < M₁ := ENNReal.coe_pos.2 (zero_lt_one.trans_le le_add_self)
  have hM₂ : (0 : ℝ≥0∞) < M₂ := ENNReal.coe_pos.2 (zero_lt_one.trans_le le_add_self)
  refine ⟨S₁ ∩ S₂ ∩ {i | (a i).mass ≤ M₁} ∩ {i | (b i).mass ≤ M₂}, Filter.inter_mem
      (Filter.inter_mem (Filter.inter_mem hS₁ hS₂)
        ((FiniteMeasure.continuous_mass.continuousAt.tendsto.comp ha).eventually
          (Iic_mem_nhds (lt_add_of_pos_right μ.mass zero_lt_one))))
      ((FiniteMeasure.continuous_mass.continuousAt.tendsto.comp hb).eventually
        (Iic_mem_nhds (lt_add_of_pos_right ν.mass zero_lt_one))), ?_⟩
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
  rcases eq_or_ne ε ∞ with rfl | _
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  let δ₁ : ℝ≥0∞ := (ε / 2) / M₂; let δ₂ : ℝ≥0∞ := (ε / 2) / M₁
  obtain ⟨K₁, hK₁, hK₁_le⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight₁
    δ₁ (ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' ENNReal.coe_ne_top)
  obtain ⟨K₂, hK₂, hK₂_le⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight₂
    δ₂ (ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' ENNReal.coe_ne_top)
  refine ⟨K₁ ×ˢ K₂, hK₁.prod hK₂, ?_⟩
  rintro _ ⟨i, ⟨⟨⟨hi₁, hi₂⟩, hma⟩, hmb⟩, rfl⟩
  rw [FiniteMeasure.toMeasure_prod, show (K₁ ×ˢ K₂)ᶜ = K₁ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ K₂ᶜ by
    ext ⟨x, y⟩; simp; tauto]
  calc ((a i : Measure α).prod (b i : Measure β)) (K₁ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ K₂ᶜ)
      ≤ (a i : Measure α) K₁ᶜ * (b i : Measure β) Set.univ +
          (a i : Measure α) Set.univ * (b i : Measure β) K₂ᶜ :=
        (measure_union_le _ _).trans_eq (by rw [Measure.prod_prod, Measure.prod_prod])
    _ ≤ δ₁ * M₂ + M₁ * δ₂ := add_le_add
        (mul_le_mul' (hK₁_le _ ⟨i, hi₁, rfl⟩) (by rw [← (b i).ennreal_mass]; exact_mod_cast hmb))
        (mul_le_mul' (by rw [← (a i).ennreal_mass]; exact_mod_cast hma) (hK₂_le _ ⟨i, hi₂, rfl⟩))
    _ = ε := by
        rw [ENNReal.div_mul_cancel hM₂.ne' ENNReal.coe_ne_top, mul_comm (M₁ : ℝ≥0∞) δ₂,
          ENNReal.div_mul_cancel hM₁.ne' ENNReal.coe_ne_top, ENNReal.add_halves]

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}

private lemma tendsto_invSpeedReal_smul_prod {ι : Type*} {l : Filter ι} {lam : ι → ℝ}
    (hlam : Tendsto lam l atTop) {muLam : ι → FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    {qLam : ι → FiniteMeasure (CoverageBall D)}
    {mu : FiniteMeasure (EuclideanSpace ℝ (Fin d))} {q : FiniteMeasure (CoverageBall D)}
    (hmu : Tendsto (fun i ↦ Real.toNNReal ((lam i) ^ (-3 : ℝ)) • muLam i) l (𝓝 mu))
    (hq : Tendsto (fun i ↦ Real.toNNReal ((lam i) ^ (2 : ℝ)) • qLam i) l (𝓝 q)) :
    (∀ᶠ i in l, Real.toNNReal (lam i)⁻¹ • ((muLam i).prod (qLam i)) =
      (Real.toNNReal ((lam i) ^ (-3 : ℝ)) • muLam i).prod
        (Real.toNNReal ((lam i) ^ (2 : ℝ)) • qLam i)) ∧
    Tendsto (fun i ↦ Real.toNNReal (lam i)⁻¹ • ((muLam i).prod (qLam i))) l (𝓝 (mu.prod q)) := by
  have hev := (hlam.eventually_gt_atTop 0).mono fun i hi ↦
    invSpeedReal_smul_prod_eq hi (muLam i) (qLam i)
  exact ⟨hev, (continuous_prod.continuousAt.tendsto.comp (hmu.prodMk_nhds hq)).congr'
    (hev.mono fun _ hi ↦ hi.symm)⟩

/-- **Joint exponential tightness (`Lemma \label{lem:expoTighT}`, `MarkSpace d D` filter version)**:
under critical spatial-coverage scaling $\lambda^{-3} \mu_\lambda \to \mu$ and
$\lambda^2 Q_\lambda \to Q$ with uniform tightness and bounded scaled connection kernel,
`jointBooleanNetworkLaw (lam i) ((muLam i).prod (qLam i)) (hp i)` is exponentially tight. -/
theorem isExponentiallyTight_jointBooleanNetworkLaw_markSpace {ι : Type*} {l : Filter ι}
    {lam : ι → ℝ} (hlam : Tendsto lam l atTop)
    {muLam : ι → FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    {qLam : ι → FiniteMeasure (CoverageBall D)}
    {mu : FiniteMeasure (EuclideanSpace ℝ (Fin d))} {q : FiniteMeasure (CoverageBall D)}
    (hmu : Tendsto (fun i ↦ Real.toNNReal ((lam i) ^ (-3 : ℝ)) • muLam i) l (𝓝 mu))
    (hq : Tendsto (fun i ↦ Real.toNNReal ((lam i) ^ (2 : ℝ)) • qLam i) l (𝓝 q))
    (hmu_tight : ∃ S₁ ∈ l, IsTightMeasureSet
      {((Real.toNNReal ((lam i) ^ (-3 : ℝ)) • muLam i :
        FiniteMeasure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d))) | i ∈ S₁})
    (hq_tight : ∃ S₂ ∈ l, IsTightMeasureSet
      {((Real.toNNReal ((lam i) ^ (2 : ℝ)) • qLam i :
        FiniteMeasure (CoverageBall D)) : Measure (CoverageBall D)) | i ∈ S₂})
    {p : ι → MarkSpace d D → MarkSpace d D → ℝ}
    (hp : ∀ i, Measurable (Function.uncurry (p i)))
    (hp_bdd : ∃ B : ℝ, ∀ᶠ i in l, ∀ u v, lam i * clamp01 (p i u v) ≤ B) :
    IsExponentiallyTight l (fun i ↦ Real.toNNReal (lam i)⁻¹)
      (fun i ↦ jointBooleanNetworkLaw (lam i) ((muLam i).prod (qLam i)) (hp i)) := by
  obtain ⟨hev, hprod⟩ := tendsto_invSpeedReal_smul_prod hlam hmu hq
  obtain ⟨S₀, hS₀, htight₀⟩ := isTightMeasureSet_prod_of_tendsto hmu hq hmu_tight hq_tight
  refine isExponentiallyTight_jointBooleanNetworkLaw hlam hprod
    ⟨_, Filter.inter_mem hS₀ hev, htight₀.subset ?_⟩ hp hp_bdd
  rintro _ ⟨i, ⟨hi₀, hi_eq⟩, rfl⟩; exact ⟨i, hi₀, by rw [← hi_eq]⟩

/-- **Joint exponential tightness (`Lemma \label{lem:expoTighT}`, `MarkSpace d D` sequential
version)**. -/
theorem isExponentiallyTight_jointBooleanNetworkLaw_markSpace_nat {lam : ℕ → ℝ}
    (hlam : Tendsto lam atTop atTop) {muLam : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    {qLam : ℕ → FiniteMeasure (CoverageBall D)}
    {mu : FiniteMeasure (EuclideanSpace ℝ (Fin d))} {q : FiniteMeasure (CoverageBall D)}
    (hmu : Tendsto (fun n ↦ Real.toNNReal ((lam n) ^ (-3 : ℝ)) • muLam n) atTop (𝓝 mu))
    (hq : Tendsto (fun n ↦ Real.toNNReal ((lam n) ^ (2 : ℝ)) • qLam n) atTop (𝓝 q))
    {p : ℕ → MarkSpace d D → MarkSpace d D → ℝ}
    (hp : ∀ n, Measurable (Function.uncurry (p n)))
    (hp_bdd : ∃ B : ℝ, ∀ᶠ n in atTop, ∀ u v, lam n * clamp01 (p n u v) ≤ B) :
    IsExponentiallyTight atTop (fun n ↦ Real.toNNReal (lam n)⁻¹)
      (fun n ↦ jointBooleanNetworkLaw (lam n) ((muLam n).prod (qLam n)) (hp n)) :=
  isExponentiallyTight_jointBooleanNetworkLaw_nat hlam
    (tendsto_invSpeedReal_smul_prod hlam hmu hq).2 hp hp_bdd

/-- **Joint exponential tightness (`Lemma \label{lem:expoTighT}`, `MarkSpace d D` continuous `ℝ`
version)**. -/
theorem isExponentiallyTight_jointBooleanNetworkLaw_markSpace_real_of_continuousOn
    {muLam : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    {qLam : ℝ → FiniteMeasure (CoverageBall D)}
    {mu : FiniteMeasure (EuclideanSpace ℝ (Fin d))} {q : FiniteMeasure (CoverageBall D)}
    (hmu : Tendsto (fun lam : ℝ ↦ Real.toNNReal (lam ^ (-3 : ℝ)) • muLam lam) atTop (𝓝 mu))
    (hq : Tendsto (fun lam : ℝ ↦ Real.toNNReal (lam ^ (2 : ℝ)) • qLam lam) atTop (𝓝 q))
    {M : ℝ}
    (hmu_cont : ContinuousOn (fun lam : ℝ ↦ Real.toNNReal (lam ^ (-3 : ℝ)) • muLam lam) (Ici M))
    (hq_cont : ContinuousOn (fun lam : ℝ ↦ Real.toNNReal (lam ^ (2 : ℝ)) • qLam lam) (Ici M))
    {p : ℝ → MarkSpace d D → MarkSpace d D → ℝ}
    (hp : ∀ lam : ℝ, Measurable (Function.uncurry (p lam)))
    (hp_bdd : ∃ B : ℝ, ∀ᶠ lam : ℝ in atTop, ∀ u v, lam * clamp01 (p lam u v) ≤ B) :
    IsExponentiallyTight atTop invSpeedReal
      (fun lam : ℝ ↦ jointBooleanNetworkLaw lam ((muLam lam).prod (qLam lam)) (hp lam)) := by
  rw [show invSpeedReal = fun lam : ℝ ↦ Real.toNNReal lam⁻¹ from
    funext fun lam ↦ (toNNReal_inv_eq_invSpeedReal lam).symm]
  exact isExponentiallyTight_jointBooleanNetworkLaw_markSpace (lam := id) tendsto_id hmu hq
    ⟨Ici M, Ici_mem_atTop M, isTightMeasureSet_of_continuousOn_tendsto hmu hmu_cont⟩
    ⟨Ici M, Ici_mem_atTop M, isTightMeasureSet_of_continuousOn_tendsto hq hq_cont⟩ hp hp_bdd

private lemma toNNReal_rpow_smul_eq {α : Type*} [MeasurableSpace α]
    {p q : ℝ} (hpq : p + q = 0) (μ : FiniteMeasure α) {lam : ℝ} (hlam : 0 < lam) :
    Real.toNNReal (lam ^ p) • (Real.toNNReal (lam ^ q) • μ) = μ := by
  rw [smul_smul, ← Real.toNNReal_mul (by positivity), ← Real.rpow_add hlam,
    hpq, Real.rpow_zero, Real.toNNReal_one, one_smul]

/-- Joint Borel measurability of the critically scaled 3D Boolean connection probability
`(u, v) ↦ lam⁻¹ * booleanConnProb3D u v`. -/
theorem measurable_scaledConnProb3D (lam : ℝ) :
    Measurable (Function.uncurry fun u v :
      MarkSpace 3 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10) ↦
        lam⁻¹ * booleanConnProb3D u v) :=
  measurable_const.mul measurable_booleanConnProb3D

/-- **Concrete `MarkSpace 3 (Metric.ball 0 10)` joint exponential tightness witness**: under
critical scaling on `Metric.ball 0 10` with critically scaled connection probability
`lam⁻¹ * booleanConnProb3D`, the joint law `jointBooleanNetworkLaw` is exponentially tight. -/
theorem isExponentiallyTight_jointBooleanNetworkLaw_ballTen_witness :
    IsExponentiallyTight atTop invSpeedReal
      (fun lam : ℝ ↦ jointBooleanNetworkLaw lam
        ((Real.toNNReal (lam ^ (3 : ℝ)) • unitBallSpatialMeasure3D).prod
          (Real.toNNReal (lam ^ (-2 : ℝ)) •
            (Measure.dirac centerUnitCoverageBall3D).toProbabilityMeasure.toFiniteMeasure))
        (measurable_scaledConnProb3D lam)) := by
  let q₀ := (Measure.dirac centerUnitCoverageBall3D).toProbabilityMeasure.toFiniteMeasure
  refine isExponentiallyTight_jointBooleanNetworkLaw_markSpace_real_of_continuousOn
    (mu := unitBallSpatialMeasure3D) (q := q₀) (M := 1)
    (tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦
      (toNNReal_rpow_smul_eq (by norm_num : (-3 : ℝ) + 3 = 0) unitBallSpatialMeasure3D h).symm))
    (tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦
      (toNNReal_rpow_smul_eq (by norm_num : (2 : ℝ) + (-2) = 0) q₀ h).symm))
    (ContinuousOn.congr (f := fun _ ↦ unitBallSpatialMeasure3D) continuousOn_const fun _ h ↦
      toNNReal_rpow_smul_eq (by norm_num) unitBallSpatialMeasure3D (lt_of_lt_of_le zero_lt_one h))
    (ContinuousOn.congr (f := fun _ ↦ q₀) continuousOn_const fun _ h ↦
      toNNReal_rpow_smul_eq (by norm_num) q₀ (lt_of_lt_of_le zero_lt_one h))
    measurable_scaledConnProb3D ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam u v
  have hpos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hprob : 0 ≤ lam⁻¹ * booleanConnProb3D u v ∧ lam⁻¹ * booleanConnProb3D u v ≤ lam⁻¹ := by
    rw [booleanConnProb3D_apply]
    exact ⟨mul_nonneg (inv_nonneg.2 hpos.le) (connectionProb_nonneg ..),
      mul_le_of_le_one_right (inv_nonneg.2 hpos.le) (connectionProb_le_one ..)⟩
  have hclamp : clamp01 (lam⁻¹ * booleanConnProb3D u v) ≤ lam⁻¹ := by
    rw [clamp01_apply, max_eq_right (le_min zero_le_one hprob.1)]; exact min_le_of_right_le hprob.2
  exact (mul_le_mul_of_nonneg_left hclamp hpos.le).trans_eq (mul_inv_cancel₀ hpos.ne')

end MarkSpaceTightness

/-! ### 4. Source discrepancy disproofs for Lemma `\label{lem:expoTighT}` -/

section ErrataDisproofs

private lemma tendsto_poissonMeasure_le_mul_prob_one {m : ℝ → ℝ≥0} {c R : ℝ}
    (hc : 0 ≤ c) (hcR : c < R)
    (hm_lim : Tendsto (fun lam : ℝ ↦ (m lam : ℝ) / lam) atTop (𝓝 c)) :
    Tendsto (fun lam : ℝ ↦ (poissonMeasure (m lam)).real {k : ℕ | (k : ℝ) ≤ R * lam})
      atTop (𝓝 1) := by
  let c' : ℝ := (c + R) / 2; have hc_lt : c < c' := by dsimp only [c']; linarith
  have hc'_pos : 0 < c' := lt_of_le_of_lt hc hc_lt
  let u₀ : ℝ := (R - c') / c'; have hu₀ : 0 < u₀ := div_pos (by dsimp only [c']; linarith) hc'_pos
  have h_compl : Tendsto (fun lam : ℝ ↦ (poissonMeasure (m lam)).real {k : ℕ | R * lam < (k : ℝ)})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (mul_pos hc'_pos (bennettRate_pos hu₀)))))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hm_lim.eventually (eventually_lt_nhds hc_lt)] with lam hlam hratio
    have hm_le : (m lam : ℝ) ≤ c' * lam := ((div_lt_iff₀ hlam).mp hratio).le
    refine (measureReal_mono (show {k : ℕ | R * lam < (k : ℝ)} ⊆
        {k : ℕ | R * lam - (m lam : ℝ) ≤ (k : ℝ) - (m lam : ℝ)} from fun _ hk ↦ by
      simp only [mem_ofPred_eq] at hk ⊢; linarith)).trans ?_
    calc (poissonMeasure (m lam)).real {k : ℕ | R * lam - (m lam : ℝ) ≤ (k : ℝ) - (m lam : ℝ)}
        ≤ Real.exp (-Real.log (1 + u₀) * (R * lam - (m lam : ℝ))) *
            mgf (fun k : ℕ ↦ (k : ℝ) - (m lam : ℝ)) (poissonMeasure (m lam))
              (Real.log (1 + u₀)) := measure_ge_le_exp_mul_mgf _ (Real.log_nonneg (by linarith))
            (integrable_exp_mul_sub_poissonMeasure _ _)
      _ = Real.exp (-Real.log (1 + u₀) * (R * lam - (m lam : ℝ)) +
            (m lam : ℝ) * bennettPhi (Real.log (1 + u₀))) := by
          rw [mgf_sub_poissonMeasure, ← Real.exp_add]
      _ ≤ Real.exp (-((c' * bennettRate u₀) * lam)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [bennettPhi_def, Real.exp_log (by linarith), bennettRate_def]
          have h1 := mul_le_mul_of_nonneg_right hm_le hu₀.le
          have h2 : c' * u₀ = R - c' := by dsimp only [u₀]; field_simp [hc'_pos.ne']
          have h_alg : -Real.log (1 + u₀) * (R * lam - (m lam : ℝ)) +
              (m lam : ℝ) * (1 + u₀ - 1 - Real.log (1 + u₀)) =
              -(c' * ((1 + u₀) * Real.log (1 + u₀) - u₀) * lam) +
                ((m lam : ℝ) * u₀ - (c' * lam) * u₀) := by
            linear_combination lam * Real.log (1 + u₀) * h2
          linarith
  refine (by simpa using tendsto_const_nhds.sub h_compl :
    Tendsto (fun lam : ℝ ↦ 1 - (poissonMeasure (m lam)).real {k : ℕ | R * lam < (k : ℝ)})
      atTop (𝓝 1)).congr' (Eventually.of_forall fun lam ↦ ?_)
  have hsum := measureReal_compl (μ := poissonMeasure (m lam))
    (s := {k : ℕ | (k : ℝ) ≤ R * lam}) (measurableSet_le measurable_from_top measurable_const)
  rw [show {k : ℕ | (k : ℝ) ≤ R * lam}ᶜ = {k : ℕ | R * lam < (k : ℝ)} by ext k; simp [not_le],
    probReal_univ] at hsum; linarith

/-- **Disproof foundation for `Lemma \label{lem:expoTighT}`**: for $N \sim \mathrm{Po}(\lambda)$
and every $s > 1$, the lower edge-count event $\binom{N}{2} \le \lambda^2 s / 2$ has probability
tending to `1` as $\lambda \to \infty$. -/
theorem tendsto_poisson_edgeCount_le_sq_prob_one {s : ℝ} (hs : 1 < s) :
    Tendsto (fun lam : ℝ ↦ (poissonMeasure (Real.toNNReal lam)).real
      {k : ℕ | (k.choose 2 : ℝ) ≤ lam ^ 2 * s / 2}) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_poissonMeasure_le_mul_prob_one
    zero_le_one (Real.lt_sqrt_of_sq_lt (by linarith)) (tendsto_const_nhds.congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ by
        dsimp only; rw [Real.coe_toNNReal lam hlam.le, div_self hlam.ne']))) tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam _
  refine measureReal_mono fun k hk ↦ ?_; simp only [mem_ofPred_eq] at hk ⊢
  calc (k.choose 2 : ℝ) ≤ (k : ℝ) ^ 2 / 2 := simpleGraph_edgeCount_le_sq_div_two k
    _ ≤ (Real.sqrt s * lam) ^ 2 / 2 := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg k) hk 2) zero_le_two
    _ = lam ^ 2 * s / 2 := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring

private lemma tendsto_exp_neg_sq_mul_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun lam : ℝ ↦ Real.exp (-lam ^ 2 * s / 2)) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  rw [show (fun lam : ℝ ↦ -lam ^ 2 * s / 2) = fun lam ↦ -(s / 2 * lam ^ 2) by ext; ring]
  exact Filter.tendsto_neg_atTop_atBot.comp
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity))

/-- **Disproof of the claimed lower-tail bound in `Lemma \label{lem:expoTighT}`**: for
$N \sim \mathrm{Po}(\lambda)$ and every $s > 1$, it is false that eventually
$\mathbb{P}(\binom{N}{2} \le \lambda^2 s / 2) \le \exp(-\lambda^2 s / 2)$. -/
theorem not_poisson_edgeCount_le_sq_prob_le_exp_neg_sq {s : ℝ} (hs : 1 < s) :
    ¬ ∀ᶠ lam : ℝ in atTop, (poissonMeasure (Real.toNNReal lam)).real
      {k : ℕ | (k.choose 2 : ℝ) ≤ lam ^ 2 * s / 2} ≤ Real.exp (-lam ^ 2 * s / 2) := fun h ↦
  absurd (le_of_tendsto_of_tendsto (tendsto_poisson_edgeCount_le_sq_prob_one hs)
    (tendsto_exp_neg_sq_mul_zero (by linarith)) h) (by norm_num)

private lemma measurableSet_mass_le {α : Type*} [MeasurableSpace α] (r : ℝ) :
    MeasurableSet {μ : FiniteMeasure α | (μ.mass : ℝ) ≤ r} :=
  measurableSet_le (NNReal.continuous_coe.measurable.comp
    (((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe).ennreal_toNNReal))
    measurable_const

/-- **Edge-mass lower-tail limit `→ 1` for `jointBooleanNetworkLaw`**: whenever the intensity mass
satisfies `(Λ lam).mass / lam → c ≥ 0` and `c ^ 2 < s`, the empirical connectivity mass satisfies
$\mathbb{P}(L_2^o(Z \times Z) \le \lambda s) \to 1$ as $\lambda \to \infty$ (for any measurable
connection probability `p`). -/
theorem tendsto_jointBooleanNetworkLaw_edgeMass_le_prob_one {Z : Type*} [MeasurableSpace Z]
    {Λ : ℝ → FiniteMeasure Z} {c s : ℝ} (hc : 0 ≤ c) (hs : c ^ 2 < s)
    (hΛ_mass : Tendsto (fun lam : ℝ ↦ ((Λ lam).mass : ℝ) / lam) atTop (𝓝 c))
    {p : ℝ → Z → Z → ℝ} (hp : ∀ lam : ℝ, Measurable (Function.uncurry (p lam))) :
    Tendsto (fun lam : ℝ ↦ (jointBooleanNetworkLaw lam (Λ lam) (hp lam)).real
      {q : FiniteMeasure Z × FiniteMeasure (Z × Z) | (q.2.mass : ℝ) ≤ lam * s})
      atTop (𝓝 1) := by
  have hs_pos : 0 < s := lt_of_le_of_lt (sq_nonneg c) hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_poissonMeasure_le_mul_prob_one hc (Real.lt_sqrt_of_sq_lt hs) hΛ_mass)
    tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  let T : Set (FiniteMeasure (Z × Z)) := {nu | (nu.mass : ℝ) ≤ lam * s}
  let S : Set (FiniteMeasure Z × FiniteMeasure (Z × Z)) := {q | (q.2.mass : ℝ) ≤ lam * s}
  have hT : MeasurableSet T := measurableSet_mass_le (lam * s)
  have hS : MeasurableSet S := hT.preimage measurable_snd
  rw [Measure.real, Measure.real]; refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rcases eq_or_ne (Λ lam) 0 with hΛ0 | hΛ_ne
  · rw [hΛ0, jointBooleanNetworkLaw_zero, Measure.dirac_apply' _ hS, Set.indicator_of_mem (show
        ((0 : FiniteMeasure Z), (0 : FiniteMeasure (Z × Z))) ∈ S by
          simp only [S, mem_ofPred_eq, FiniteMeasure.zero_mass, NNReal.coe_zero]; positivity),
      Pi.one_apply]; exact prob_le_one
  · have _ : Nonempty Z := nonempty_of_finiteMeasure_ne_zero' hΛ_ne
    rw [jointBooleanNetworkLaw_ne_zero lam hΛ_ne (hp lam), jointBooleanSampleLaw_def,
      Measure.map_apply ((measurable_empiricalMarkFiniteMeasure lam).prodMap measurable_id) hS,
      show Prod.map (fun cfg : ℕ × (ℕ → Z) ↦ empiricalMarkFiniteMeasure lam cfg.1 cfg.2)
          (@id (FiniteMeasure (Z × Z))) ⁻¹' S = Set.univ ×ˢ T by ext ⟨cfg, nu⟩; simp [S, T],
      Measure.compProd_apply_prod MeasurableSet.univ hT, setLIntegral_univ]
    let A : Set (ℕ × (ℕ → Z)) := {k : ℕ | (k : ℝ) ≤ Real.sqrt s * lam} ×ˢ Set.univ
    have hA : MeasurableSet A :=
      (measurableSet_le measurable_from_top measurable_const).prod MeasurableSet.univ
    let P := poissonConfigSampleLaw (Λ lam).mass ((Λ lam).normalize : Measure Z)
    rw [show (poissonMeasure (Λ lam).mass) {k : ℕ | (k : ℝ) ≤ Real.sqrt s * lam} = P A by
        dsimp only [P]; rw [poissonConfigSampleLaw_eq_poissonTupleSampleLaw,
          poissonTupleSampleLaw_def, Measure.prod_prod, measure_univ, mul_one],
      ← one_mul (P A), ← setLIntegral_const A 1, ← lintegral_indicator hA]
    refine lintegral_mono fun cfg ↦ ?_
    by_cases hcfg : cfg ∈ A
    · rw [Set.indicator_of_mem hcfg, condConnectivityKernel_apply]
      have hsub_compl : Tᶜ ⊆ {nu : FiniteMeasure (Z × Z) |
          nu.mass ≤ Real.toNNReal lam⁻¹ * (2 * cfg.1.choose 2 : ℝ≥0)}ᶜ := by
        intro nu hnu hmass; apply hnu; change (nu.mass : ℝ) ≤ lam * s
        have h1 : (nu.mass : ℝ) ≤ Real.toNNReal lam⁻¹ * (2 * (cfg.1.choose 2 : ℝ)) := by
          exact_mod_cast hmass
        rw [Real.coe_toNNReal _ (inv_nonneg.2 hlam.le)] at h1
        calc (nu.mass : ℝ) ≤ lam⁻¹ * (2 * (cfg.1.choose 2 : ℝ)) := h1
          _ ≤ lam⁻¹ * (lam ^ 2 * s) := mul_le_mul_of_nonneg_left
              (le_trans (by linarith [simpleGraph_edgeCount_le_sq_div_two cfg.1])
                ((pow_le_pow_left₀ (Nat.cast_nonneg cfg.1) hcfg.1 2).trans_eq
                  (by rw [mul_pow, Real.sq_sqrt hs_pos.le]; ring))) (inv_nonneg.2 hlam.le)
          _ = lam * s := by field_simp [hlam.ne']
      have hadd := measure_add_measure_compl (μ := condConnectivityLaw lam (p lam) cfg.1 cfg.2) hT
      rw [le_zero_iff.mp ((measure_mono hsub_compl).trans_eq
        (condConnectivityLaw_compl_mass_le_eq_zero lam (p lam) cfg.1 cfg.2)),
        add_zero, measure_univ] at hadd; exact hadd.symm.le
    · rw [Set.indicator_of_notMem hcfg]; exact zero_le

private lemma mass_smul_finiteMeasure {α : Type*} [MeasurableSpace α] (c : ℝ≥0)
    (μ : FiniteMeasure α) : (c • μ).mass = c * μ.mass := ENNReal.coe_injective <| by
  rw [FiniteMeasure.ennreal_mass, FiniteMeasure.toMeasure_smul, smul_apply, ENNReal.smul_def,
    smul_eq_mul, ← μ.ennreal_mass, ENNReal.coe_mul]

private lemma toFiniteMeasure_mass_eq_one {α : Type*} [MeasurableSpace α]
    (P : ProbabilityMeasure α) : P.toFiniteMeasure.mass = 1 := ENNReal.coe_injective <| by
  rw [FiniteMeasure.ennreal_mass, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    measure_univ, ENNReal.coe_one]

/-- **Concrete `MarkSpace 3 (Metric.ball 0 10)` edge-mass tail disproof
(`Lemma \label{lem:expoTighT}`)**: using the normalized 3D unit-ball spatial measure and
unit-radius coverage ball on `Metric.ball 0 10`, for every $s > 1$ the empirical connectivity mass
satisfies $\mathbb{P}(L_2^o(Z \times Z) \le \lambda s) \to 1$, refuting both the claimed
$\exp(-\lambda^2 s / 2)$ and $\exp(-\lambda s)$ upper bounds. -/
theorem not_jointBooleanNetworkLaw_edgeMass_le_exp_neg_sq {s : ℝ} (hs : 1 < s) :
    Tendsto (fun lam : ℝ ↦ (jointBooleanNetworkLaw lam
        ((Real.toNNReal (lam ^ (3 : ℝ)) •
            unitBallSpatialMeasure3D.normalize.toFiniteMeasure).prod
          (Real.toNNReal (lam ^ (-2 : ℝ)) •
            (Measure.dirac centerUnitCoverageBall3D).toProbabilityMeasure.toFiniteMeasure))
        measurable_booleanConnProb3D).real
        {q : FiniteMeasure (MarkSpace 3 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10)) ×
            FiniteMeasure (MarkSpace 3 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10) ×
              MarkSpace 3 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10)) |
          (q.2.mass : ℝ) ≤ lam * s}) atTop (𝓝 1) ∧
      (¬ ∀ᶠ lam : ℝ in atTop, (jointBooleanNetworkLaw lam
        ((Real.toNNReal (lam ^ (3 : ℝ)) •
            unitBallSpatialMeasure3D.normalize.toFiniteMeasure).prod
          (Real.toNNReal (lam ^ (-2 : ℝ)) •
            (Measure.dirac centerUnitCoverageBall3D).toProbabilityMeasure.toFiniteMeasure))
        measurable_booleanConnProb3D).real
        {q | (q.2.mass : ℝ) ≤ lam * s} ≤ Real.exp (-lam ^ 2 * s / 2)) ∧
      (¬ ∀ᶠ lam : ℝ in atTop, (jointBooleanNetworkLaw lam
        ((Real.toNNReal (lam ^ (3 : ℝ)) •
            unitBallSpatialMeasure3D.normalize.toFiniteMeasure).prod
          (Real.toNNReal (lam ^ (-2 : ℝ)) •
            (Measure.dirac centerUnitCoverageBall3D).toProbabilityMeasure.toFiniteMeasure))
        measurable_booleanConnProb3D).real
        {q | (q.2.mass : ℝ) ≤ lam * s} ≤ Real.exp (-lam * s)) := by
  let mu₀ := unitBallSpatialMeasure3D.normalize.toFiniteMeasure
  let q₀ := (Measure.dirac centerUnitCoverageBall3D).toProbabilityMeasure.toFiniteMeasure
  let Λ : ℝ → FiniteMeasure (MarkSpace 3 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10)) :=
    fun lam ↦ (Real.toNNReal (lam ^ (3 : ℝ)) • mu₀).prod (Real.toNNReal (lam ^ (-2 : ℝ)) • q₀)
  have htend := tendsto_jointBooleanNetworkLaw_edgeMass_le_prob_one
    (Z := MarkSpace 3 (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10)) zero_le_one
    (by nlinarith : (1 : ℝ) ^ 2 < s) (tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono
      fun lam hlam ↦ by
        dsimp only; rw [show ((Λ lam).mass : ℝ) = lam by
          dsimp only [Λ]
          rw [FiniteMeasure.mass_prod, mass_smul_finiteMeasure, mass_smul_finiteMeasure,
            toFiniteMeasure_mass_eq_one, toFiniteMeasure_mass_eq_one, mul_one, mul_one,
            NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
            Real.coe_toNNReal _ (by positivity), ← Real.rpow_add hlam,
            show (3 : ℝ) + (-2 : ℝ) = 1 by norm_num, Real.rpow_one], div_self hlam.ne']))
    (fun _ ↦ measurable_booleanConnProb3D)
  refine ⟨htend, fun hsq ↦ ?_, fun hlin ↦ ?_⟩
  · exact absurd (le_of_tendsto_of_tendsto htend (tendsto_exp_neg_sq_mul_zero (by linarith)) hsq)
      (by norm_num)
  · exact absurd (le_of_tendsto_of_tendsto htend (Real.tendsto_exp_atBot.comp <| by
      rw [show (fun lam : ℝ ↦ -lam * s) = fun lam ↦ -(s * lam) by ext; ring]
      exact Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by linarith))) hlin)
      (by norm_num)

end ErrataDisproofs

end Papers.arxiv_2108_11820
