module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Feng Zhu, Cunhua Pan, Hong
   Ren, Kezhi Wang, "Statistical CSI-Based Transmission Design for Reconfigurable Intelligent
   Surface-aided Massive MIMO Systems with Hardware Impairments", arXiv:2110.06439 (v1),
   https://arxiv.org/abs/2110.06439. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_06439.Defs
public import Papers.arxiv_2110_06439.Moments
public import Papers.arxiv_2110_06439.GaussianTools

/-!
# Product-Measure Marginalization & Second-Order Channel Moments

Formalizes Fubini/marginalization infrastructure over `baseMeasure` and the second-order
cascaded and combined channel moments (`HWI.tex:455` and compiled eq. (14) ``) of Dai
et al., `arXiv:2110.06439v1`:
- Product-measure marginalization and `MemLp` integrability bounds on `baseMeasure`.
- Second-order cascaded RIS channel entry expectation `E{|v_{k_m}|^2}` (`HWI.tex:455`).
- Second-order combined channel entry expectation `E{|g_{k_m}|^2}` and noise power expectation
  `E^k_{noise}(Θ) = E{‖g_k‖^2}` (compiled eq. (14) ``).
-/

open scoped ENNReal NNReal BigOperators Matrix ComplexOrder
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2110_06439

public section

private lemma sq_norm_ofReal_sqrt {x : ℝ} (hx : 0 ≤ x) : ‖(Real.sqrt x : ℂ)‖ ^ 2 = x := by
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hx]

/-! ### 1. Marginalization & `MemLp` Helpers on `baseMeasure` -/

/-- Product uniform measure on RIS phase-noise vectors `θ̂`. -/
noncomputable def θNoiseMeas (sys : SystemParams) : Measure (Fin sys.N → ℝ) :=
  Measure.pi fun _ : Fin sys.N ↦ uniformCentered (sys.k_r * Real.pi)

theorem θNoiseMeas_def (sys : SystemParams) :
    θNoiseMeas sys = Measure.pi fun _ : Fin sys.N ↦ uniformCentered (sys.k_r * Real.pi) := by
  unfold θNoiseMeas; rfl

/-- Product i.i.d. `CN(0, 1)` measure on NLoS RIS-BS channel matrices `H̃_{rb}`. -/
noncomputable def risBsNlosMeas (sys : SystemParams) :
    Measure (Fin sys.M → Fin sys.N → ℂ) :=
  Measure.pi fun _ : Fin sys.M ↦ Measure.pi fun _ : Fin sys.N ↦ complexGaussian1D 0 1

theorem risBsNlosMeas_def (sys : SystemParams) :
    risBsNlosMeas sys =
      Measure.pi fun _ : Fin sys.M ↦ Measure.pi fun _ : Fin sys.N ↦ complexGaussian1D 0 1 := by
  unfold risBsNlosMeas; rfl

/-- Product i.i.d. `CN(0, 1)` measure on NLoS user-RIS channel vectors `h̃_k`. -/
noncomputable def userRisNlosMeas (sys : SystemParams) :
    Measure (Fin sys.K → Fin sys.N → ℂ) :=
  Measure.pi fun _ : Fin sys.K ↦ Measure.pi fun _ : Fin sys.N ↦ complexGaussian1D 0 1

theorem userRisNlosMeas_def (sys : SystemParams) :
    userRisNlosMeas sys =
      Measure.pi fun _ : Fin sys.K ↦ Measure.pi fun _ : Fin sys.N ↦ complexGaussian1D 0 1 := by
  unfold userRisNlosMeas; rfl

/-- Product i.i.d. `CN(0, 1)` measure on NLoS direct-link vectors `d̃_k`. -/
noncomputable def directNlosMeas (sys : SystemParams) :
    Measure (Fin sys.K → Fin sys.M → ℂ) :=
  Measure.pi fun _ : Fin sys.K ↦ Measure.pi fun _ : Fin sys.M ↦ complexGaussian1D 0 1

theorem directNlosMeas_def (sys : SystemParams) :
    directNlosMeas sys =
      Measure.pi fun _ : Fin sys.K ↦ Measure.pi fun _ : Fin sys.M ↦ complexGaussian1D 0 1 := by
  unfold directNlosMeas; rfl

/-- Product i.i.d. `CN(0, 1)` measure on transmitted user symbol vectors `x`. -/
noncomputable def signalMeas (sys : SystemParams) : Measure (Fin sys.K → ℂ) :=
  Measure.pi fun _ : Fin sys.K ↦ complexGaussian1D 0 1

theorem signalMeas_def (sys : SystemParams) :
    signalMeas sys = Measure.pi fun _ : Fin sys.K ↦ complexGaussian1D 0 1 := by
  unfold signalMeas; rfl

/-- Product `CN(0, k_u p_k)` measure on transmitter hardware-impairment distortion `z_t`. -/
noncomputable def txDistMeas (sys : SystemParams) : Measure (Fin sys.K → ℂ) :=
  Measure.pi fun k : Fin sys.K ↦ complexGaussian1D 0 (sys.k_u * sys.p k)

theorem txDistMeas_def (sys : SystemParams) :
    txDistMeas sys = Measure.pi fun k : Fin sys.K ↦ complexGaussian1D 0 (sys.k_u * sys.p k) := by
  unfold txDistMeas; rfl

/-- Product `CN(0, σ^2)` measure on receiver AWGN vectors `n`. -/
noncomputable def awgnMeas (sys : SystemParams) : Measure (Fin sys.M → ℂ) :=
  Measure.pi fun _ : Fin sys.M ↦ complexGaussian1D 0 sys.σSq

theorem awgnMeas_def (sys : SystemParams) :
    awgnMeas sys = Measure.pi fun _ : Fin sys.M ↦ complexGaussian1D 0 sys.σSq := by
  unfold awgnMeas; rfl

/-- `θNoiseMeas sys` is a probability measure. -/
instance instIsProbabilityMeasureΘNoiseMeas (sys : SystemParams) :
    IsProbabilityMeasure (θNoiseMeas sys) := by
  rw [θNoiseMeas_def]; infer_instance

/-- `risBsNlosMeas sys` is a probability measure. -/
instance instIsProbabilityMeasureRisBsNlosMeas (sys : SystemParams) :
    IsProbabilityMeasure (risBsNlosMeas sys) := by
  rw [risBsNlosMeas_def]; infer_instance

/-- `userRisNlosMeas sys` is a probability measure. -/
instance instIsProbabilityMeasureUserRisNlosMeas (sys : SystemParams) :
    IsProbabilityMeasure (userRisNlosMeas sys) := by
  rw [userRisNlosMeas_def]; infer_instance

/-- `directNlosMeas sys` is a probability measure. -/
instance instIsProbabilityMeasureDirectNlosMeas (sys : SystemParams) :
    IsProbabilityMeasure (directNlosMeas sys) := by
  rw [directNlosMeas_def]; infer_instance

/-- `signalMeas sys` is a probability measure. -/
instance instIsProbabilityMeasureSignalMeas (sys : SystemParams) :
    IsProbabilityMeasure (signalMeas sys) := by
  rw [signalMeas_def]; infer_instance

/-- `txDistMeas sys` is a probability measure. -/
instance instIsProbabilityMeasureTxDistMeas (sys : SystemParams) :
    IsProbabilityMeasure (txDistMeas sys) := by
  rw [txDistMeas_def]; infer_instance

/-- `awgnMeas sys` is a probability measure. -/
instance instIsProbabilityMeasureAwgnMeas (sys : SystemParams) :
    IsProbabilityMeasure (awgnMeas sys) := by
  rw [awgnMeas_def]; infer_instance

/-- Joint sample space `(θ̂, H̃_{rb}, h̃)` for RIS-cascaded channel randomness. -/
abbrev RisSpace (sys : SystemParams) : Type :=
  (Fin sys.N → ℝ) × (Fin sys.M → Fin sys.N → ℂ) × (Fin sys.K → Fin sys.N → ℂ)

/-- Product probability measure on `RisSpace sys`. -/
noncomputable def risMeas (sys : SystemParams) : Measure (RisSpace sys) :=
  (θNoiseMeas sys).prod ((risBsNlosMeas sys).prod (userRisNlosMeas sys))

theorem risMeas_def (sys : SystemParams) :
    risMeas sys = (θNoiseMeas sys).prod ((risBsNlosMeas sys).prod (userRisNlosMeas sys)) := by
  unfold risMeas; rfl

/-- Joint channel sample space `RisSpace sys × (Fin sys.K → Fin sys.M → ℂ)` including `d̃`. -/
abbrev ChanSpace (sys : SystemParams) : Type :=
  RisSpace sys × (Fin sys.K → Fin sys.M → ℂ)

/-- Product probability measure on `ChanSpace sys`. -/
noncomputable def chanMeas (sys : SystemParams) : Measure (ChanSpace sys) :=
  (risMeas sys).prod (directNlosMeas sys)

theorem chanMeas_def (sys : SystemParams) :
    chanMeas sys = (risMeas sys).prod (directNlosMeas sys) := by
  unfold chanMeas; rfl

/-- `risMeas sys` is a probability measure. -/
instance instIsProbabilityMeasureRisMeas (sys : SystemParams) :
    IsProbabilityMeasure (risMeas sys) := by
  rw [risMeas_def]; infer_instance

/-- `chanMeas sys` is a probability measure. -/
instance instIsProbabilityMeasureChanMeas (sys : SystemParams) :
    IsProbabilityMeasure (chanMeas sys) := by
  rw [chanMeas_def]; infer_instance

/-- Marginalizes a function of a single entry `(i₁, i₂)` over an i.i.d. `CN(0, 1)` matrix. -/
lemma integral_eval_pi_pi {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (i₁ : ι₁) (i₂ : ι₂) (f : ℂ → ℝ) (hf : Continuous f) :
    (∫ M : ι₁ → ι₂ → ℂ, f (M i₁ i₂)
      ∂Measure.pi fun _ : ι₁ ↦ Measure.pi fun _ : ι₂ ↦ complexGaussian1D 0 1) =
      ∫ z : ℂ, f z ∂complexGaussian1D 0 1 := by
  rw [integral_eval_pi (fun _ : ι₁ ↦ Measure.pi fun _ : ι₂ ↦ complexGaussian1D 0 1) i₁
      (fun row : ι₂ → ℂ ↦ f (row i₂))
      (by fun_prop : Continuous fun row : ι₂ → ℂ ↦ f (row i₂)).aestronglyMeasurable,
    integral_eval_pi (fun _ : ι₂ ↦ complexGaussian1D 0 1) i₂ f hf.aestronglyMeasurable]

/-- Marginalizes a function of row `i₁` over an i.i.d. `CN(0, 1)` matrix. -/
lemma integral_eval_pi_row {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (i₁ : ι₁) (f : (ι₂ → ℂ) → ℝ) (hf : Continuous f) :
    (∫ M : ι₁ → ι₂ → ℂ, f (M i₁)
      ∂Measure.pi fun _ : ι₁ ↦ Measure.pi fun _ : ι₂ ↦ complexGaussian1D 0 1) =
      ∫ row : ι₂ → ℂ, f row ∂Measure.pi fun _ : ι₂ ↦ complexGaussian1D 0 1 :=
  integral_eval_pi (fun _ : ι₁ ↦ Measure.pi fun _ : ι₂ ↦ complexGaussian1D 0 1) i₁ f
    hf.aestronglyMeasurable

/-- Sum expansion of the cascaded RIS channel entry `v_{k_m}`. -/
lemma risChannelElem_eq_sum (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (ω₀ : BaseSample sys) (k : Fin sys.K) (m : Fin sys.M) :
    risChannelElem sys θ ω₀ k m =
      ∑ n : Fin sys.N, risBsChannel sys ω₀ m n *
        Complex.exp (((θ n + ω₀.1 n : ℝ) : ℂ) * Complex.I) * userRisChannel sys ω₀ k n := by
  apply add_left_cancel (a := directChannel sys ω₀ k m)
  rw [← combinedChannelVec_eq_direct_add_ris, combinedChannelVec_apply]

/-- Projection from `baseMeasure sys` onto `risMeas sys` is measure-preserving. -/
lemma measurePreserving_ris (sys : SystemParams) :
    MeasurePreserving (fun ω₀ : BaseSample sys ↦ (ω₀.1, ω₀.2.1, ω₀.2.2.1))
      (baseMeasure sys) (risMeas sys) := by
  rw [baseMeasure_def, risMeas_def, ← θNoiseMeas_def, ← risBsNlosMeas_def, ← userRisNlosMeas_def]
  exact (MeasurePreserving.id (θNoiseMeas sys)).prod
    ((MeasurePreserving.id (risBsNlosMeas sys)).prod measurePreserving_fst)

/-- Inverse product-measure associativity isomorphism `α × (β × γ) → (α × β) × γ`. -/
lemma mp_prod_assoc_symm {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ξ : Measure γ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] :
    MeasurePreserving (fun x : α × β × γ ↦ ((x.1, x.2.1), x.2.2))
      (μ.prod (ν.prod ξ)) ((μ.prod ν).prod ξ) :=
  (measurePreserving_prodAssoc μ ν ξ).symm

/-- Product-measure associativity isomorphism `(α × β) × γ → α × (β × γ)`. -/
lemma mp_prod_assoc {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ξ : Measure γ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] :
    MeasurePreserving (fun x : (α × β) × γ ↦ (x.1.1, (x.1.2, x.2)))
      ((μ.prod ν).prod ξ) (μ.prod (ν.prod ξ)) :=
  measurePreserving_prodAssoc μ ν ξ

/-- Projection from `baseMeasure sys` onto `chanMeas sys` is measure-preserving. -/
lemma measurePreserving_chan (sys : SystemParams) :
    MeasurePreserving (fun ω₀ : BaseSample sys ↦ ((ω₀.1, ω₀.2.1, ω₀.2.2.1), ω₀.2.2.2.1))
      (baseMeasure sys) (chanMeas sys) := by
  have hp1 : MeasurePreserving
      (fun ω₀ : BaseSample sys ↦ (ω₀.1, (ω₀.2.1, (ω₀.2.2.1, ω₀.2.2.2.1))))
      (baseMeasure sys)
      ((θNoiseMeas sys).prod ((risBsNlosMeas sys).prod
        ((userRisNlosMeas sys).prod (directNlosMeas sys)))) := by
    rw [baseMeasure_def, ← θNoiseMeas_def, ← risBsNlosMeas_def, ← userRisNlosMeas_def,
      ← directNlosMeas_def]
    exact (MeasurePreserving.id (θNoiseMeas sys)).prod
      ((MeasurePreserving.id (risBsNlosMeas sys)).prod
        ((MeasurePreserving.id (userRisNlosMeas sys)).prod measurePreserving_fst))
  have ha := mp_prod_assoc_symm (θNoiseMeas sys) (risBsNlosMeas sys)
    ((userRisNlosMeas sys).prod (directNlosMeas sys))
  have hb := mp_prod_assoc_symm ((θNoiseMeas sys).prod (risBsNlosMeas sys))
    (userRisNlosMeas sys) (directNlosMeas sys)
  have hc : MeasurePreserving
      (fun x : (((Fin sys.N → ℝ) × (Fin sys.M → Fin sys.N → ℂ)) ×
          (Fin sys.K → Fin sys.N → ℂ)) × (Fin sys.K → Fin sys.M → ℂ) ↦
        ((x.1.1.1, x.1.1.2, x.1.2), x.2))
      ((((θNoiseMeas sys).prod (risBsNlosMeas sys)).prod (userRisNlosMeas sys)).prod
        (directNlosMeas sys))
      (chanMeas sys) := by
    rw [chanMeas_def, risMeas_def]
    exact (mp_prod_assoc (θNoiseMeas sys) (risBsNlosMeas sys) (userRisNlosMeas sys)).prod
      (MeasurePreserving.id (directNlosMeas sys))
  exact hc.comp (hb.comp (ha.comp hp1))

/-- Iterated Fubini integration over `(θ̂, H̃_{rb}, h̃)` on `baseMeasure sys`. -/
lemma integral_baseMeasure_θHh (sys : SystemParams)
    (f : (Fin sys.N → ℝ) → (Fin sys.M → Fin sys.N → ℂ) → (Fin sys.K → Fin sys.N → ℂ) → ℝ)
    (hf : Integrable (fun q : RisSpace sys ↦ f q.1 q.2.1 q.2.2) (risMeas sys))
    (hfH : ∀ θ_hat, Integrable (fun r : (Fin sys.M → Fin sys.N → ℂ) ×
        (Fin sys.K → Fin sys.N → ℂ) ↦ f θ_hat r.1 r.2)
      ((risBsNlosMeas sys).prod (userRisNlosMeas sys))) :
    (∫ ω₀, f ω₀.1 ω₀.2.1 ω₀.2.2.1 ∂baseMeasure sys) =
      ∫ θ_hat, ∫ H, ∫ h, f θ_hat H h ∂userRisNlosMeas sys ∂risBsNlosMeas sys ∂θNoiseMeas sys := by
  rw [integral_measurePreserving (measurePreserving_ris sys) (by fun_prop)
      (fun q : RisSpace sys ↦ f q.1 q.2.1 q.2.2) hf.1]
  rw [risMeas_def] at hf ⊢
  rw [integral_prod _ hf]
  refine integral_congr_ae (ae_of_all _ fun θ_hat ↦ integral_prod _ (hfH θ_hat))

/-- Fubini integration splitting `baseMeasure sys` into `risMeas sys` and `directNlosMeas sys`. -/
lemma integral_baseMeasure_ris_dir (sys : SystemParams)
    (f : RisSpace sys → (Fin sys.K → Fin sys.M → ℂ) → ℝ)
    (hf : Integrable (fun p : ChanSpace sys ↦ f p.1 p.2) (chanMeas sys)) :
    (∫ ω₀, f (ω₀.1, ω₀.2.1, ω₀.2.2.1) ω₀.2.2.2.1 ∂baseMeasure sys) =
      ∫ q : RisSpace sys, ∫ d, f q d ∂directNlosMeas sys ∂risMeas sys := by
  rw [integral_measurePreserving (measurePreserving_chan sys) (by fun_prop)
      (fun p : ChanSpace sys ↦ f p.1 p.2) hf.1]
  rw [chanMeas_def] at hf ⊢
  rw [integral_prod _ hf]

/-- Marginalizes an integral depending only on `RisSpace sys` from `baseMeasure sys` to
`risMeas sys`. -/
lemma integral_baseMeasure_ris (sys : SystemParams) (f : RisSpace sys → ℝ)
    (hf : AEStronglyMeasurable f (risMeas sys)) :
    (∫ ω₀, f (ω₀.1, ω₀.2.1, ω₀.2.2.1) ∂baseMeasure sys) = ∫ q : RisSpace sys, f q ∂risMeas sys :=
  integral_measurePreserving (measurePreserving_ris sys) (by fun_prop) f hf

/-- `MemLp` membership for an entry of an i.i.d. `CN(0, 1)` matrix. -/
lemma memLp_pi_pi_entry {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (i₁ : ι₁) (i₂ : ι₂) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun M : ι₁ → ι₂ → ℂ ↦ M i₁ i₂) p
      (Measure.pi fun _ : ι₁ ↦ Measure.pi fun _ : ι₂ ↦ complexGaussian1D 0 1) :=
  memLp_eval_pi (fun _ : ι₁ ↦ Measure.pi fun _ : ι₂ ↦ complexGaussian1D 0 1) i₁
    (memLp_eval_pi (fun _ : ι₂ ↦ complexGaussian1D 0 1) i₂ (memLp_id_complexGaussian1D 0 1 p hp))

/-- Cascaded RIS channel entry `v_{k_m}` viewed directly as a map on `RisSpace sys`. -/
noncomputable def risElemOnRis (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (k : Fin sys.K) (m : Fin sys.M) (q : RisSpace sys) : ℂ :=
  ∑ n : Fin sys.N,
    (Real.sqrt sys.ν : ℂ) *
      ((Real.sqrt (sys.ρ / (sys.ρ + 1)) : ℂ) * losRisBsChannel sys m n +
        (Real.sqrt (1 / (sys.ρ + 1)) : ℂ) * q.2.1 m n) *
    Complex.exp (((θ n + q.1 n : ℝ) : ℂ) * Complex.I) *
    ((Real.sqrt (sys.μ k) : ℂ) *
      ((Real.sqrt (sys.ε k / (sys.ε k + 1)) : ℂ) * userRisSteeringVec sys k n +
        (Real.sqrt (1 / (sys.ε k + 1)) : ℂ) * q.2.2 k n))

lemma risElemOnRis_def (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (k : Fin sys.K) (m : Fin sys.M) (q : RisSpace sys) :
    risElemOnRis sys θ k m q =
      ∑ n : Fin sys.N,
        (Real.sqrt sys.ν : ℂ) *
          ((Real.sqrt (sys.ρ / (sys.ρ + 1)) : ℂ) * losRisBsChannel sys m n +
            (Real.sqrt (1 / (sys.ρ + 1)) : ℂ) * q.2.1 m n) *
        Complex.exp (((θ n + q.1 n : ℝ) : ℂ) * Complex.I) *
        ((Real.sqrt (sys.μ k) : ℂ) *
          ((Real.sqrt (sys.ε k / (sys.ε k + 1)) : ℂ) * userRisSteeringVec sys k n +
            (Real.sqrt (1 / (sys.ε k + 1)) : ℂ) * q.2.2 k n)) := by
  unfold risElemOnRis; rfl

/-- Continuity of `risElemOnRis` on `RisSpace sys`. -/
lemma continuous_risElemOnRis (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (k : Fin sys.K) (m : Fin sys.M) : Continuous (risElemOnRis sys θ k m) := by
  unfold risElemOnRis
  fun_prop

/-- Compatibility of `risChannelElem` and `risElemOnRis`. -/
lemma risChannelElem_eq_risElemOnRis (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (k : Fin sys.K) (m : Fin sys.M) (ω₀ : BaseSample sys) :
    risChannelElem sys θ ω₀ k m = risElemOnRis sys θ k m (ω₀.1, ω₀.2.1, ω₀.2.2.1) := by
  rw [risChannelElem_eq_sum]
  simp only [risElemOnRis, risBsChannel_apply, userRisChannel_apply]

/-- `MemLp 4` for `risElemOnRis` under `risMeas sys`. -/
lemma memLp_risElemOnRis (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (k : Fin sys.K) (m : Fin sys.M) :
    MemLp (risElemOnRis sys θ k m) 4 (risMeas sys) := by
  let _ : ENNReal.HolderTriple 8 8 4 := holderTriple_eight_eight_four
  let _ : ENNReal.HolderTriple ⊤ 4 4 := ⟨by simp⟩
  refine memLp_finset_sum_aux Finset.univ _ fun n _ ↦ ?_
  have hH : MemLp (fun q : RisSpace sys ↦ (Real.sqrt sys.ν : ℂ) *
      ((Real.sqrt (sys.ρ / (sys.ρ + 1)) : ℂ) * losRisBsChannel sys m n +
        (Real.sqrt (1 / (sys.ρ + 1)) : ℂ) * q.2.1 m n)) 8 (risMeas sys) :=
    ((memLp_const _).add
      ((memLp_comp_measurePreserving (measurePreserving_fst.comp measurePreserving_snd)
        (memLp_pi_pi_entry m n 8 (by simp))).const_mul _)).const_mul _
  have hh : MemLp (fun q : RisSpace sys ↦ (Real.sqrt (sys.μ k) : ℂ) *
      ((Real.sqrt (sys.ε k / (sys.ε k + 1)) : ℂ) * userRisSteeringVec sys k n +
        (Real.sqrt (1 / (sys.ε k + 1)) : ℂ) * q.2.2 k n)) 8 (risMeas sys) :=
    ((memLp_const _).add
      ((memLp_comp_measurePreserving (measurePreserving_snd.comp measurePreserving_snd)
        (memLp_pi_pi_entry k n 8 (by simp))).const_mul _)).const_mul _
  have he : MemLp (fun q : RisSpace sys ↦
      Complex.exp (((θ n + q.1 n : ℝ) : ℂ) * Complex.I)) ⊤ (risMeas sys) :=
    memLp_top_of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by
      rw [Complex.norm_exp_ofReal_mul_I])
  have hHh : MemLp (fun q : RisSpace sys ↦
      ((Real.sqrt sys.ν : ℂ) *
        ((Real.sqrt (sys.ρ / (sys.ρ + 1)) : ℂ) * losRisBsChannel sys m n +
          (Real.sqrt (1 / (sys.ρ + 1)) : ℂ) * q.2.1 m n)) *
      ((Real.sqrt (sys.μ k) : ℂ) *
        ((Real.sqrt (sys.ε k / (sys.ε k + 1)) : ℂ) * userRisSteeringVec sys k n +
          (Real.sqrt (1 / (sys.ε k + 1)) : ℂ) * q.2.2 k n))) 4 (risMeas sys) :=
    hH.mul hh
  have hprod : MemLp (fun q : RisSpace sys ↦
      Complex.exp (((θ n + q.1 n : ℝ) : ℂ) * Complex.I) *
        (((Real.sqrt sys.ν : ℂ) *
          ((Real.sqrt (sys.ρ / (sys.ρ + 1)) : ℂ) * losRisBsChannel sys m n +
            (Real.sqrt (1 / (sys.ρ + 1)) : ℂ) * q.2.1 m n)) *
         ((Real.sqrt (sys.μ k) : ℂ) *
          ((Real.sqrt (sys.ε k / (sys.ε k + 1)) : ℂ) * userRisSteeringVec sys k n +
            (Real.sqrt (1 / (sys.ε k + 1)) : ℂ) * q.2.2 k n)))) 4 (risMeas sys) :=
    he.mul hHh
  exact hprod.ae_eq (ae_of_all _ fun q ↦ by ring)

/-- `MemLp 4` for `risChannelElem` under `baseMeasure sys`. -/
lemma memLp_risChannelElem_base (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (k : Fin sys.K) (m : Fin sys.M) :
    MemLp (fun ω₀ : BaseSample sys ↦ risChannelElem sys θ ω₀ k m) 4 (baseMeasure sys) := by
  simp_rw [risChannelElem_eq_risElemOnRis]
  exact memLp_comp_measurePreserving (measurePreserving_ris sys)
    (memLp_risElemOnRis sys θ k m)

/-- `MemLp p` for `directChannel` under `baseMeasure sys`. -/
lemma memLp_directChannel_base (sys : SystemParams) (k : Fin sys.K) (m : Fin sys.M)
    (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω₀ : BaseSample sys ↦ directChannel sys ω₀ k m) p (baseMeasure sys) := by
  simp_rw [directChannel_apply]
  rw [baseMeasure_def]
  exact (memLp_comp_measurePreserving
    (measurePreserving_fst.comp
      (measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd)))
    (memLp_pi_pi_entry k m p hp)).const_mul _

/-- `MemLp 4` for `combinedChannelVec` under `baseMeasure sys`. -/
lemma memLp_combinedChannelVec_base (sys : SystemParams) (θ : Fin sys.N → ℝ)
    (k : Fin sys.K) (m : Fin sys.M) :
    MemLp (fun ω₀ : BaseSample sys ↦ combinedChannelVec sys θ ω₀ k m) 4 (baseMeasure sys) := by
  simp_rw [combinedChannelVec_eq_direct_add_ris]
  exact (memLp_directChannel_base sys k m 4 (by simp)).add (memLp_risChannelElem_base sys θ k m)

/-! ### 2. Second-Order Cascaded & Direct Moments (`HWI.tex:455`, compiled eq. (14) ``) -/

/-- Second-order moment of the cascaded RIS channel entry `E{|v_{k_m}|^2}`
(`HWI.tex`, line 455). -/
theorem integral_norm_sq_risChannelElem (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k : Fin sys.K) (m : Fin sys.M) :
    (∫ ω₀, ‖risChannelElem sys θ ω₀ k m‖ ^ 2 ∂baseMeasure sys) =
      channelScale sys k *
        (sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ + sys.ρ * sys.N + sys.ε k * sys.N + sys.N) := by
  let c₁ : ℂ := (Real.sqrt sys.ν : ℂ) * (Real.sqrt (sys.ρ / (sys.ρ + 1)) : ℂ)
  let c₂ : ℂ := (Real.sqrt sys.ν : ℂ) * (Real.sqrt (1 / (sys.ρ + 1)) : ℂ)
  let d₁ : ℂ := (Real.sqrt (sys.μ k) : ℂ) * (Real.sqrt (sys.ε k / (sys.ε k + 1)) : ℂ)
  let d₂ : ℂ := (Real.sqrt (sys.μ k) : ℂ) * (Real.sqrt (1 / (sys.ε k + 1)) : ℂ)
  let μ23 := (risBsNlosMeas sys).prod (userRisNlosMeas sys)
  have hmem23 : ∀ θ_hat, MemLp (fun r : (Fin sys.M → Fin sys.N → ℂ) ×
      (Fin sys.K → Fin sys.N → ℂ) ↦ risElemOnRis sys θ k m (θ_hat, r.1, r.2)) 4 μ23 := by
    intro θ_hat
    let _ : ENNReal.HolderTriple 8 8 4 := holderTriple_eight_eight_four
    refine memLp_finset_sum_aux Finset.univ _ fun n _ ↦ ?_
    have hH : MemLp (fun r : (Fin sys.M → Fin sys.N → ℂ) ×
        (Fin sys.K → Fin sys.N → ℂ) ↦ c₁ * losRisBsChannel sys m n + c₂ * r.1 m n) 8 μ23 :=
      (memLp_const _).add
        ((memLp_comp_measurePreserving measurePreserving_fst
          (memLp_pi_pi_entry m n 8 (by simp))).const_mul _)
    have hh : MemLp (fun r : (Fin sys.M → Fin sys.N → ℂ) ×
        (Fin sys.K → Fin sys.N → ℂ) ↦
        d₁ * userRisSteeringVec sys k n + d₂ * r.2 k n) 8 μ23 :=
      (memLp_const _).add
        ((memLp_comp_measurePreserving measurePreserving_snd
          (memLp_pi_pi_entry k n 8 (by simp))).const_mul _)
    have hHh : MemLp (fun r : (Fin sys.M → Fin sys.N → ℂ) ×
        (Fin sys.K → Fin sys.N → ℂ) ↦
        (c₁ * losRisBsChannel sys m n + c₂ * r.1 m n) *
          (d₁ * userRisSteeringVec sys k n + d₂ * r.2 k n)) 4 μ23 :=
      hH.mul hh
    exact (hHh.const_mul (Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I))).ae_eq
      (ae_of_all _ fun r ↦ by simp [c₁, c₂, d₁, d₂]; ring)
  simp_rw [risChannelElem_eq_risElemOnRis]
  rw [integral_baseMeasure_θHh sys (fun θ_hat H h ↦ ‖risElemOnRis sys θ k m (θ_hat, H, h)‖ ^ 2)
    (integrable_norm_sq_of_four (memLp_risElemOnRis sys θ k m))
    (fun θ_hat ↦ integrable_norm_sq_of_four (hmem23 θ_hat))]
  have step_h : ∀ (θ_hat : Fin sys.N → ℝ) (H : Fin sys.M → Fin sys.N → ℂ),
      (∫ h, ‖risElemOnRis sys θ k m (θ_hat, H, h)‖ ^ 2 ∂userRisNlosMeas sys) =
        ‖∑ n : Fin sys.N, (c₁ * losRisBsChannel sys m n + c₂ * H m n) *
          Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
          (d₁ * userRisSteeringVec sys k n)‖ ^ 2 +
        ∑ n : Fin sys.N, ‖(c₁ * losRisBsChannel sys m n + c₂ * H m n) *
          Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) * d₂‖ ^ 2 := by
    intro θ_hat H
    let α : Fin sys.N → ℂ := fun n ↦
      (c₁ * losRisBsChannel sys m n + c₂ * H m n) *
        Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) * d₂
    have hsplit : (fun h : Fin sys.K → Fin sys.N → ℂ ↦
        ‖risElemOnRis sys θ k m (θ_hat, H, h)‖ ^ 2) =
        fun h ↦ ‖(∑ n : Fin sys.N, (c₁ * losRisBsChannel sys m n + c₂ * H m n) *
            Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
            (d₁ * userRisSteeringVec sys k n)) +
          ∑ n : Fin sys.N, α n * h k n‖ ^ 2 := by
      funext h; congr 2
      simp only [risElemOnRis, c₁, c₂, d₁, d₂, α, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; ring
    rw [hsplit, userRisNlosMeas_def]
    rw [integral_eval_pi_row k (fun hk : Fin sys.N → ℂ ↦ ‖_ + ∑ n, α n * hk n‖ ^ 2) (by fun_prop),
      integral_norm_sq_add_sum_mul_complexGaussianPi (fun _ ↦ zero_le_one) _ α]
    simp [α]
  simp_rw [step_h]
  have step_H : ∀ θ_hat : Fin sys.N → ℝ,
      (∫ H, (‖∑ n : Fin sys.N, (c₁ * losRisBsChannel sys m n + c₂ * H m n) *
          Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
          (d₁ * userRisSteeringVec sys k n)‖ ^ 2 +
        ∑ n : Fin sys.N, ‖(c₁ * losRisBsChannel sys m n + c₂ * H m n) *
          Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) * d₂‖ ^ 2) ∂risBsNlosMeas sys) =
      ‖c₁ * d₁‖ ^ 2 * ‖risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat)‖ ^ 2 +
        (sys.N : ℝ) * ‖c₂ * d₁‖ ^ 2 + (sys.N : ℝ) * ‖c₁ * d₂‖ ^ 2 +
        (sys.N : ℝ) * ‖c₂ * d₂‖ ^ 2 := by
    intro θ_hat
    let β : Fin sys.N → ℂ := fun n ↦
      c₂ * Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
        (d₁ * userRisSteeringVec sys k n)
    have hsp : (fun H : Fin sys.M → Fin sys.N → ℂ ↦
          ‖∑ n : Fin sys.N, (c₁ * losRisBsChannel sys m n + c₂ * H m n) *
            Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
            (d₁ * userRisSteeringVec sys k n)‖ ^ 2) =
          fun H ↦ ‖(c₁ * d₁ * bsSteeringVec sys m *
            risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat)) +
            ∑ n : Fin sys.N, β n * H m n‖ ^ 2 := by
      funext H; congr 2
      have hterm_eq : ∀ n : Fin sys.N,
          (c₁ * losRisBsChannel sys m n + c₂ * H m n) *
            Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
            (d₁ * userRisSteeringVec sys k n) =
          (c₁ * d₁) * (losRisBsChannel sys m n *
            Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
            userRisSteeringVec sys k n) + β n * H m n := fun n ↦ by simp only [β]; ring
      simp_rw [hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [losRisBs_mul_noisyPhase_mul_losUserRis sys k θ θ_hat m]; ring
    have hterm1 : (∫ H : Fin sys.M → Fin sys.N → ℂ,
        ‖∑ n : Fin sys.N, (c₁ * losRisBsChannel sys m n + c₂ * H m n) *
          Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
          (d₁ * userRisSteeringVec sys k n)‖ ^ 2 ∂risBsNlosMeas sys) =
        ‖c₁ * d₁‖ ^ 2 * ‖risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat)‖ ^ 2 +
          (sys.N : ℝ) * ‖c₂ * d₁‖ ^ 2 := by
      rw [hsp, risBsNlosMeas_def]
      rw [integral_eval_pi_row m (fun Hm : Fin sys.N → ℂ ↦ ‖_ + ∑ n, β n * Hm n‖ ^ 2) (by fun_prop),
        integral_norm_sq_add_sum_mul_complexGaussianPi (fun _ ↦ zero_le_one) _ β]
      have hb_norm : ∀ n : Fin sys.N, ‖β n‖ ^ 2 = ‖c₂ * d₁‖ ^ 2 := fun n ↦ by
        simp only [β, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_userRisSteeringVec,
          mul_one, mul_pow]
      simp [norm_bsSteeringVec, mul_pow, hb_norm]
    have hint_n : ∀ n : Fin sys.N,
        Integrable (fun H : Fin sys.M → Fin sys.N → ℂ ↦
          ‖(c₁ * losRisBsChannel sys m n + c₂ * H m n) *
            Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) * d₂‖ ^ 2)
          (risBsNlosMeas sys) := fun n ↦
      integrable_norm_sq_of_memLp_two
        ((((memLp_const _).add ((memLp_pi_pi_entry m n 2 (by simp)).const_mul _)).mul_const
          _).mul_const _)
    have hterm2 : (∫ H : Fin sys.M → Fin sys.N → ℂ,
        ∑ n : Fin sys.N, ‖(c₁ * losRisBsChannel sys m n + c₂ * H m n) *
          Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) * d₂‖ ^ 2 ∂risBsNlosMeas sys) =
        (sys.N : ℝ) * ‖c₁ * d₂‖ ^ 2 + (sys.N : ℝ) * ‖c₂ * d₂‖ ^ 2 := by
      rw [integral_finset_sum_integrable Finset.univ _ fun n _ ↦ hint_n n]
      have hsingle : ∀ n : Fin sys.N,
          (∫ H : Fin sys.M → Fin sys.N → ℂ,
            ‖(c₁ * losRisBsChannel sys m n + c₂ * H m n) *
              Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) * d₂‖ ^ 2 ∂risBsNlosMeas sys) =
            ‖c₁ * d₂‖ ^ 2 + ‖c₂ * d₂‖ ^ 2 := by
        intro n
        have hrew_n : (fun H : Fin sys.M → Fin sys.N → ℂ ↦
            ‖(c₁ * losRisBsChannel sys m n + c₂ * H m n) *
              Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) * d₂‖ ^ 2) =
            fun H ↦ ‖(c₁ * losRisBsChannel sys m n *
              Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) * d₂) +
              (c₂ * Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) * d₂) * H m n‖ ^ 2 := by
          funext H; congr 1; ring_nf
        rw [hrew_n, risBsNlosMeas_def]
        rw [integral_eval_pi_pi m n (fun z : ℂ ↦ ‖_ + _ * z‖ ^ 2) (by fun_prop),
          integral_norm_sq_const_add_mul_complexGaussian1D _ _ zero_le_one]
        simp only [losRisBsChannel_apply, norm_mul, norm_bsSteeringVec, norm_star,
          norm_risBsSteeringVec, Complex.norm_exp_ofReal_mul_I, mul_one, one_mul, mul_pow]
      simp_rw [hsingle]; simp
    have hint_1 : Integrable (fun H : Fin sys.M → Fin sys.N → ℂ ↦
        ‖∑ n : Fin sys.N, (c₁ * losRisBsChannel sys m n + c₂ * H m n) *
          Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
          (d₁ * userRisSteeringVec sys k n)‖ ^ 2) (risBsNlosMeas sys) := by
      rw [hsp]
      refine integrable_norm_sq_of_memLp_two ((memLp_const _).add ?_)
      exact memLp_finset_sum_aux Finset.univ _ fun n _ ↦
        (memLp_pi_pi_entry m n 2 (by simp)).const_mul _
    rw [integral_add hint_1 (integrable_finset_sum_aux Finset.univ _ fun n _ ↦ hint_n n),
      hterm1, hterm2]
    ring
  simp_rw [step_H]
  have hint_proj : Integrable (fun θ_hat : Fin sys.N → ℝ ↦
      ‖risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat)‖ ^ 2) (θNoiseMeas sys) := by
    simp_rw [risAngleProj_noisyRisPhaseMatrix]
    refine Integrable.of_bound
      (by fun_prop : Continuous fun θ_hat : Fin sys.N → ℝ ↦
        ‖∑ n : Fin sys.N, star (risBsSteeringVec sys n) *
          Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
          userRisSteeringVec sys k n‖ ^ 2).aestronglyMeasurable
      ((sys.N : ℝ) ^ 2) (ae_of_all _ fun θ_hat ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    have hb : ‖∑ n : Fin sys.N, star (risBsSteeringVec sys n) *
          Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
          userRisSteeringVec sys k n‖ ≤ sys.N := by
      calc ‖∑ n : Fin sys.N, star (risBsSteeringVec sys n) *
            Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
            userRisSteeringVec sys k n‖
          ≤ ∑ n : Fin sys.N, ‖star (risBsSteeringVec sys n) *
            Complex.exp (((θ n + θ_hat n : ℝ) : ℂ) * Complex.I) *
            userRisSteeringVec sys k n‖ := norm_sum_le _ _
        _ = sys.N := by
            simp only [norm_mul, norm_star, norm_risBsSteeringVec, norm_userRisSteeringVec,
              Complex.norm_exp_ofReal_mul_I, mul_one, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
    gcongr
  have hrew_θ : (fun θ_hat : Fin sys.N → ℝ ↦
      ‖c₁ * d₁‖ ^ 2 * ‖risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat)‖ ^ 2 +
        (sys.N : ℝ) * ‖c₂ * d₁‖ ^ 2 + (sys.N : ℝ) * ‖c₁ * d₂‖ ^ 2 +
        (sys.N : ℝ) * ‖c₂ * d₂‖ ^ 2) =
      fun θ_hat ↦ (‖c₁ * d₁‖ ^ 2 * ‖risAngleProj sys k (noisyRisPhaseMatrix θ θ_hat)‖ ^ 2) +
        ((sys.N : ℝ) * ‖c₂ * d₁‖ ^ 2 + (sys.N : ℝ) * ‖c₁ * d₂‖ ^ 2 +
          (sys.N : ℝ) * ‖c₂ * d₂‖ ^ 2) := by
    funext θ_hat; ring
  rw [hrew_θ, integral_add (hint_proj.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul, θNoiseMeas_def]
  rw [integral_risAngleProj_norm_sq sys hvalid θ k]
  have hρ1 : 0 ≤ sys.ρ + 1 := by linarith [hvalid.ρ_nonneg]
  have hε1 : 0 ≤ sys.ε k + 1 := by linarith [hvalid.ε_nonneg k]
  have hc1_sq : ‖c₁‖ ^ 2 = sys.ν * (sys.ρ / (sys.ρ + 1)) := by
    simp only [c₁, norm_mul, mul_pow, sq_norm_ofReal_sqrt hvalid.ν_nonneg,
      sq_norm_ofReal_sqrt (div_nonneg hvalid.ρ_nonneg hρ1)]
  have hc2_sq : ‖c₂‖ ^ 2 = sys.ν * (1 / (sys.ρ + 1)) := by
    simp only [c₂, norm_mul, mul_pow, sq_norm_ofReal_sqrt hvalid.ν_nonneg,
      sq_norm_ofReal_sqrt (div_nonneg zero_le_one hρ1)]
  have hd1_sq : ‖d₁‖ ^ 2 = sys.μ k * (sys.ε k / (sys.ε k + 1)) := by
    simp only [d₁, norm_mul, mul_pow, sq_norm_ofReal_sqrt (hvalid.μ_nonneg k),
      sq_norm_ofReal_sqrt (div_nonneg (hvalid.ε_nonneg k) hε1)]
  have hd2_sq : ‖d₂‖ ^ 2 = sys.μ k * (1 / (sys.ε k + 1)) := by
    simp only [d₂, norm_mul, mul_pow, sq_norm_ofReal_sqrt (hvalid.μ_nonneg k),
      sq_norm_ofReal_sqrt (div_nonneg zero_le_one hε1)]
  simp only [norm_mul, mul_pow, hc1_sq, hc2_sq, hd1_sq, hd2_sq, channelScale_def, div_eq_mul_inv,
    mul_inv]
  ring

/-- Second-order moment of the combined channel entry `E{|g_{k_m}|^2}`
(`HWI.tex`, compiled eq. (14) ``). -/
theorem integral_norm_sq_combinedChannelVec (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k : Fin sys.K) (m : Fin sys.M) :
    (∫ ω₀, ‖combinedChannelVec sys θ ω₀ k m‖ ^ 2 ∂baseMeasure sys) =
      sys.ξ k + channelScale sys k *
        (sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ + sys.ρ * sys.N + sys.ε k * sys.N + sys.N) := by
  have hmem_chan : MemLp (fun p : ChanSpace sys ↦
      risElemOnRis sys θ k m p.1 + (Real.sqrt (sys.ξ k) : ℂ) * p.2 k m) 2 (chanMeas sys) :=
    ((memLp_comp_measurePreserving measurePreserving_fst
      (memLp_risElemOnRis sys θ k m)).mono_exponent (by norm_num)).add
      ((memLp_comp_measurePreserving measurePreserving_snd
        (memLp_pi_pi_entry k m 2 (by simp))).const_mul _)
  have hrew : (fun ω₀ : BaseSample sys ↦ ‖combinedChannelVec sys θ ω₀ k m‖ ^ 2) =
      fun ω₀ ↦ ‖risElemOnRis sys θ k m (ω₀.1, ω₀.2.1, ω₀.2.2.1) +
        (Real.sqrt (sys.ξ k) : ℂ) * ω₀.2.2.2.1 k m‖ ^ 2 := by
    funext ω₀
    rw [combinedChannelVec_eq_direct_add_ris, directChannel_apply, risChannelElem_eq_risElemOnRis,
      add_comm]
  rw [hrew, integral_baseMeasure_ris_dir sys
    (fun q d ↦ ‖risElemOnRis sys θ k m q + (Real.sqrt (sys.ξ k) : ℂ) * d k m‖ ^ 2)
    (integrable_norm_sq_of_memLp_two hmem_chan)]
  have hstep_d : ∀ q : RisSpace sys,
      (∫ d : Fin sys.K → Fin sys.M → ℂ,
        ‖risElemOnRis sys θ k m q + (Real.sqrt (sys.ξ k) : ℂ) * d k m‖ ^ 2 ∂directNlosMeas sys) =
        ‖risElemOnRis sys θ k m q‖ ^ 2 + sys.ξ k := by
    intro q
    rw [directNlosMeas_def]
    rw [integral_eval_pi_pi k m (fun z : ℂ ↦ ‖_ + _ * z‖ ^ 2) (by fun_prop),
      integral_norm_sq_const_add_mul_complexGaussian1D _ _ zero_le_one,
      sq_norm_ofReal_sqrt (hvalid.ξ_nonneg k), one_mul]
  simp_rw [hstep_d]
  have hint_ris : Integrable (fun q : RisSpace sys ↦ ‖risElemOnRis sys θ k m q‖ ^ 2)
      (risMeas sys) := integrable_norm_sq_of_four (memLp_risElemOnRis sys θ k m)
  rw [integral_add hint_ris (integrable_const _), integral_const, probReal_univ, one_smul,
    ← integral_baseMeasure_ris sys _ hint_ris.1]
  simp_rw [← risChannelElem_eq_risElemOnRis]
  rw [integral_norm_sq_risChannelElem sys hvalid θ k m, add_comm]

/-- Closed-form noise power expectation `E^k_{noise}(Θ) = E{‖g_k‖^2}`
(`HWI.tex`, compiled eq. (14) ``). -/
theorem expNoise_eq (sys : SystemParams) (hvalid : sys.Valid)
    (θ : Fin sys.N → ℝ) (k : Fin sys.K) :
    expNoise sys θ k =
      (sys.M : ℝ) *
        (channelScale sys k * sys.ρ * sys.ε k * phaseNoiseCoeff sys k θ +
          channelScale sys k * (sys.N : ℝ) * (sys.ρ + sys.ε k + 1) + sys.ξ k) := by
  rw [expNoise_def,
    integral_finset_sum_integrable Finset.univ _ fun m _ ↦
      integrable_norm_sq_of_four (memLp_combinedChannelVec_base sys θ k m)]
  simp_rw [integral_norm_sq_combinedChannelVec sys hvalid θ k _, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end

end Papers.arxiv_2110_06439
