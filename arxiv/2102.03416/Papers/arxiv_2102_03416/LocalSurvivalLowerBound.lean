module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. M. B. Nascimento, "Multiple Phase
   Transitions for an Infinite System of Spiking Neurons", arXiv:2102.03416,
   https://arxiv.org/abs/2102.03416, DOI: https://doi.org/10.1007/s10955-022-02931-5. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.OneDependentOriented
public import Papers.arxiv_2102_03416.LocalSurvivalFront

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2102_03416.UpperBounds
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Renewal.Excess.Memoryless

/-!
# Local Survival Lower Bound (Proposition 4)

Proves Proposition 4 (`\label{prop4}`) of `arXiv:2102.03416` under standard Lean axioms: on every
regular tree $\mathbb{T}_d$ ($d \ge 2$), $\gamma_1 > 0$ for `etaProcess` and $\gamma_l > 0$ for
every valid weight matrix $w$. Using `LocalSurvivalFront`, we bound front travel times via a
martingale/Chebyshev L² tail estimate, couple a Bramson–Durrett $1$-dependent oriented percolation
process via `ProbabilityTheory.parityInfiniteReturn_pos`, and transfer survival from `[-N, N]` to
`unitConfig 0` on `ℤ` and thence to `𝕋_d` via `intToRegularTreeEmb`.

## Main declarations

* `Papers.«arxiv-2102.03416».exists_gamma_pos_probEtaLocalSurvival_intGraph_pos`: existence of
  $\gamma > 0$ with positive local survival probability for `etaProcess` on $\mathbb{Z}$.
* `Papers.«arxiv-2102.03416».gammaEtaLocal_pos`: $\gamma_1 > 0$ on $\mathbb{T}_d$ ($d \ge 2$).
* `Papers.«arxiv-2102.03416».proposition4_gammaLocal_pos`: Proposition 4 (`\label{prop4}`),
  $\gamma_l > 0$ on $\mathbb{T}_d$ ($d \ge 2$) for every valid weight matrix $w$.

## Source correspondence

* `main.tex`: Section `\label{SEC3}`, Proposition `\label{prop4}`.

## Formalization notes

None (note: in the proof of Proposition 4 at `main.tex:437`, the leak expectation bound on
`(-4N, 4N) × [0, (5/2)N]` is written `2 γ N (8N + 1)` instead of `(5/2) γ N (8N + 1)`, which
does not affect the small-`γ` bound used here).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_03416

/-! ### Part 3: Chebyshev Tail Bound for `frontTime` and Coordinate Probabilities -/

private lemma measurable_frontFirstArrivalAfter_uncurry :
    Measurable fun p : ℝ × (ℕ → ℝ) ↦ frontFirstArrivalAfter p.1 p.2 := by
  classical
  simp_rw [frontFirstArrivalAfter_def]
  have hrc : Measurable fun p : ℝ × (ℕ → ℝ) ↦ renewalCount streamCoord p.1.toNNReal p.2 := by
    rw [show (fun p : ℝ × (ℕ → ℝ) ↦ renewalCount streamCoord p.1.toNNReal p.2) =
      fun p ↦ ∑' n : ℕ, if arrival streamCoord (n + 1) p.2 ≤ p.1.toNNReal then 1 else 0 from
      funext fun p ↦ renewalCount_def streamCoord p.1.toNNReal p.2]
    exact Measurable.tsum fun n ↦ Measurable.ite (measurableSet_le
      ((measurable_arrival measurable_streamCoord (n + 1)).comp measurable_snd)
      measurable_fst.real_toNNReal) measurable_const measurable_const
  have hlim_meas : MeasurableSet
      {p : ℝ × (ℕ → ℝ) | Tendsto (fun n ↦ arrival streamCoord n p.2) atTop atTop} := by
    rw [show {p : ℝ × (ℕ → ℝ) | _} =
        ⋂ k : ℕ, ⋃ n : ℕ, {p : ℝ × (ℕ → ℝ) | (k : ℝ≥0) ≤ arrival streamCoord n p.2} by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, tendsto_atTop,
        eventually_atTop]
      exact ⟨fun h k ↦ let ⟨N, hN⟩ := h (k : ℝ≥0); ⟨N, hN N le_rfl⟩, fun h b ↦ by
        obtain ⟨k, hk⟩ := exists_nat_ge (b : ℝ); obtain ⟨N, hN⟩ := h k
        exact ⟨N, fun n hn ↦ (by exact_mod_cast hk : b ≤ (k : ℝ≥0)).trans
          (hN.trans (monotone_arrival (T := streamCoord) p.2 hn))⟩⟩]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
      measurableSet_le measurable_const ((measurable_arrival measurable_streamCoord n).comp
        measurable_snd)
  have hcnt : Measurable fun p : ℝ × (ℕ → ℝ) ↦ renewalCountNat streamCoord p.1.toNNReal p.2 := by
    rw [show (fun p : ℝ × (ℕ → ℝ) ↦ renewalCountNat streamCoord p.1.toNNReal p.2) =
      fun p ↦ if Tendsto (fun n ↦ arrival streamCoord n p.2) atTop atTop then
        ⌊(renewalCount streamCoord p.1.toNNReal p.2).toReal⌋₊ else 0 from
      funext fun p ↦ renewalCountNat_def streamCoord p.1.toNNReal p.2]
    exact Measurable.ite hlim_meas (Nat.measurable_floor.comp hrc.ennreal_toReal) measurable_const
  exact (show Measurable fun q : ℕ × (ℕ → ℝ) ↦ streamArrival 1 q.1 q.2 from fun s hs ↦ by
    rw [show (fun q : ℕ × (ℕ → ℝ) ↦ streamArrival 1 q.1 q.2) ⁻¹' s =
      ⋃ n : ℕ, ({n} : Set ℕ) ×ˢ (streamArrival 1 n ⁻¹' s) by ext ⟨n, w⟩; simp]
    exact MeasurableSet.iUnion fun n ↦
      (measurableSet_singleton n).prod (measurable_streamArrival 1 n hs)).comp
    (hcnt.prodMk measurable_snd)

private lemma measurable_frontTime (b₀ step : ℤ) (r : ℕ) :
    Measurable fun ω : NeuronClockSample ℤ ↦ frontTime ω b₀ step r := by
  induction r with
  | zero => simp_rw [frontTime_zero]; exact measurable_const
  | succ _ ih =>
    simp_rw [frontTime_succ]
    exact measurable_frontFirstArrivalAfter_uncurry.comp (ih.prodMk (measurable_pi_apply _))

private lemma indepFun_neuronGraphicalMeasure_restrict {S₁ S₂ : Set (NeuronClockIndex ℤ)}
    (hS : Disjoint S₁ S₂) :
    IndepFun (fun (ω : NeuronClockSample ℤ) (i : S₁) ↦ ω i.1)
      (fun (ω : NeuronClockSample ℤ) (i : S₂) ↦ ω i.1) (neuronGraphicalMeasure ℤ) :=
  (show iIndepFun (fun (i : NeuronClockIndex ℤ) (ω : NeuronClockSample ℤ) ↦ ω i)
    (neuronGraphicalMeasure ℤ) by
    rw [neuronGraphicalMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id).indepFun_set
    S₁ S₂ hS fun i ↦ measurable_pi_apply i

private lemma frontTime_factors_of_subset {S : Set (NeuronClockIndex ℤ)} (b₀ step : ℤ) (r : ℕ)
    (hsub : ∀ j < r, (.inl (b₀ + (j : ℤ) * step) : NeuronClockIndex ℤ) ∈ S) :
    ∃ f : (S → ℕ → ℝ) → ℝ, Measurable f ∧ ∀ ω : NeuronClockSample ℤ,
      frontTime ω b₀ step r = f (fun i ↦ ω i.1) := by
  induction r with
  | zero => exact ⟨fun _ ↦ 0, measurable_const, fun ω ↦ frontTime_zero ω b₀ step⟩
  | succ r ih =>
    obtain ⟨f, hf, hfeq⟩ := ih fun j hj ↦ hsub j (Nat.lt_succ_of_lt hj)
    let idx : S := ⟨.inl (b₀ + (r : ℤ) * step), hsub r (Nat.lt_succ_self r)⟩
    exact ⟨fun u ↦ frontFirstArrivalAfter (f u) (u idx),
      measurable_frontFirstArrivalAfter_uncurry.comp (hf.prodMk (measurable_pi_apply idx)),
      fun ω ↦ by rw [frontTime_succ, hfeq ω]⟩

private lemma indepFun_frontTime_next {b₀ step : ℤ} (hstep : step ≠ 0) (r : ℕ) :
    IndepFun (fun ω : NeuronClockSample ℤ ↦ frontTime ω b₀ step r)
      (fun ω : NeuronClockSample ℤ ↦ ω (.inl (b₀ + (r : ℤ) * step)))
      (neuronGraphicalMeasure ℤ) := by
  let S₁ : Set (NeuronClockIndex ℤ) := {c | ∃ j < r, c = .inl (b₀ + (j : ℤ) * step)}
  let S₂ : Set (NeuronClockIndex ℤ) := {.inl (b₀ + (r : ℤ) * step)}
  obtain ⟨f, hf, hfeq⟩ := frontTime_factors_of_subset (S := S₁) b₀ step r fun j hj ↦ ⟨j, hj, rfl⟩
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ ⟨j, hj, hEq⟩ hc2 ↦ by
    subst hEq; simp only [S₂, Set.mem_singleton_iff, Sum.inl.injEq] at hc2
    rcases mul_eq_zero.mp (by linarith : ((j : ℤ) - (r : ℤ)) * step = 0) with h | h <;>
      [omega; exact hstep h]
  convert (indepFun_neuronGraphicalMeasure_restrict hdisj).comp hf
    (measurable_pi_apply (⟨.inl (b₀ + (r : ℤ) * step), Set.mem_singleton _⟩ : S₂)) using 1
  · exact funext hfeq
  · rfl

private lemma measurePreserving_eval_poissonStreamMeasure (n : ℕ) :
    MeasurePreserving (fun w : ℕ → ℝ ↦ w n) poissonStreamMeasure (expMeasure 1) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [poissonStreamMeasure_def]; exact measurePreserving_eval_infinitePi _ n

private lemma lintegral_sq_sub_frontFirstArrivalAfter {s : ℝ} (hs : 0 ≤ s) (r : ℕ) :
    ∫⁻ w, ENNReal.ofReal ((frontFirstArrivalAfter s w - ((r + 1 : ℕ) : ℝ)) ^ 2)
        ∂poissonStreamMeasure =
      ENNReal.ofReal ((s - (r : ℝ)) ^ 2 + 1) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hind : iIndepFun streamCoord poissonStreamMeasure := by
    rw [poissonStreamMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x.toNNReal) fun _ ↦ measurable_id.real_toNNReal
  have hsc (n : ℕ) : HasLaw (fun w : ℕ → ℝ ↦ (streamCoord n w : ℝ)) (expMeasure (1 : ℝ≥0))
      poissonStreamMeasure :=
    ⟨(NNReal.continuous_coe.measurable.comp (measurable_streamCoord n)).aemeasurable, by
      rw [← (by simpa using (measurePreserving_eval_poissonStreamMeasure n).map_eq :
        poissonStreamMeasure.map (fun w : ℕ → ℝ ↦ w n) = expMeasure (1 : ℝ≥0))]
      exact Measure.map_congr (ae_pos_poissonStreamMeasure.mono fun w hw ↦ by
        dsimp only; rw [streamCoord_apply, Real.coe_toNNReal _ (hw n).le])⟩
  rw [lintegral_congr_ae (ae_tendsto_arrival_streamCoord_atTop.mono fun _ hlim ↦ by
      rw [frontFirstArrivalAfter_eq_add_renewalExcess hs hlim])]
  let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((s + x - ((r + 1 : ℕ) : ℝ)) ^ 2)
  have hf_m : Measurable f := ENNReal.measurable_ofReal.comp
    (((measurable_const.add measurable_id).sub measurable_const).pow_const 2)
  have hg_m : Measurable fun w : ℕ → ℝ ↦ (renewalExcess streamCoord s.toNNReal w : ℝ) :=
    NNReal.continuous_coe.measurable.comp
      (measurable_renewalExcess measurable_streamCoord s.toNNReal)
  have hmap_ex : Measure.map (fun w : ℕ → ℝ ↦ (renewalExcess streamCoord s.toNNReal w : ℝ))
      poissonStreamMeasure = expMeasure 1 := by
    have hlaw := hasLaw_renewalExcess_expMeasure (r := (1 : ℝ≥0))
      measurable_streamCoord hind hsc s.toNNReal
    simpa [NNReal.coe_one] using hlaw.map_eq
  change ∫⁻ a : ℕ → ℝ, f (renewalExcess streamCoord s.toNNReal a : ℝ) ∂poissonStreamMeasure = _
  rw [← lintegral_map hf_m hg_m, hmap_ex]
  have hint1 : Integrable (fun x : ℝ ↦ x) (expMeasure 1) := by
    simpa using integrable_pow_expMeasure one_pos 1
  have hint2 := integrable_pow_expMeasure one_pos 2
  have hint12 : Integrable (fun x : ℝ ↦ x ^ 2 + (2 * (s - (r : ℝ) - 1)) * x) (expMeasure 1) :=
    hint2.add (hint1.const_mul _)
  have hpoly : (fun x : ℝ ↦ (s + x - ((r + 1 : ℕ) : ℝ)) ^ 2) =
      fun x ↦ (x ^ 2 + (2 * (s - (r : ℝ) - 1)) * x) + (s - (r : ℝ) - 1) ^ 2 :=
    funext fun x ↦ by push_cast; ring
  rw [← ofReal_integral_eq_lintegral_ofReal (hpoly ▸ hint12.add (integrable_const _))
        (ae_of_all _ fun _ ↦ sq_nonneg _),
    hpoly, integral_add hint12 (integrable_const _), integral_add hint2 (hint1.const_mul _),
    integral_const_mul, integral_sq_expMeasure one_pos, integral_id_expMeasure one_pos,
    integral_const]
  simp only [probReal_univ, smul_eq_mul, one_pow, div_one, inv_one]; congr 1; ring

private lemma lintegral_sq_sub_frontTime {b₀ step : ℤ} (hstep : step ≠ 0) (r : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((frontTime ω b₀ step r - (r : ℝ)) ^ 2) ∂(neuronGraphicalMeasure ℤ) =
      ENNReal.ofReal (r : ℝ) := by
  let μ := neuronGraphicalMeasure ℤ
  induction r with
  | zero => simp [frontTime_zero]
  | succ r ih =>
    let X := fun ω : NeuronClockSample ℤ ↦ frontTime ω b₀ step r
    let Y := fun ω : NeuronClockSample ℤ ↦ ω (.inl (b₀ + (r : ℤ) * step))
    have hX : Measurable X := measurable_frontTime b₀ step r; have hY : Measurable Y :=
      measurable_pi_apply _
    have hmap : μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod poissonStreamMeasure := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp
        (indepFun_frontTime_next hstep r)]
      congr 1; dsimp only [μ, Y]; rw [neuronGraphicalMeasure_def]
      exact (measurePreserving_eval_infinitePi _ _).map_eq
    have hf : Measurable fun p : ℝ × (ℕ → ℝ) ↦
        ENNReal.ofReal ((frontFirstArrivalAfter p.1 p.2 - ((r + 1 : ℕ) : ℝ)) ^ 2) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_frontFirstArrivalAfter_uncurry.sub measurable_const).pow_const 2)
    have hae : ∀ᵐ s ∂(μ.map X), 0 ≤ s :=
      (ae_map_iff hX.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr
        (ae_of_all _ fun ω ↦ frontTime_nonneg ω b₀ step r)
    rw [show ∫⁻ ω, ENNReal.ofReal ((frontTime ω b₀ step (r + 1) - ((r + 1 : ℕ) : ℝ)) ^ 2) ∂μ =
        ∫⁻ p, ENNReal.ofReal ((frontFirstArrivalAfter p.1 p.2 - ((r + 1 : ℕ) : ℝ)) ^ 2)
          ∂((μ.map X).prod poissonStreamMeasure) by
        rw [← hmap, lintegral_map hf (hX.prodMk hY)]; simp_rw [frontTime_succ]; rfl,
      lintegral_prod _ hf.aemeasurable,
      lintegral_congr_ae (hae.mono fun _ hs ↦ lintegral_sq_sub_frontFirstArrivalAfter hs r),
      lintegral_map (f := fun s : ℝ ↦ ENNReal.ofReal ((s - (r : ℝ)) ^ 2 + 1))
        (ENNReal.measurable_ofReal.comp (((measurable_id.sub measurable_const).pow_const 2).add
          measurable_const)) hX,
      show (fun ω ↦ ENNReal.ofReal ((X ω - (r : ℝ)) ^ 2 + 1)) =
          fun ω ↦ ENNReal.ofReal ((X ω - (r : ℝ)) ^ 2) + 1 from
        funext fun _ ↦ by rw [ENNReal.ofReal_add (sq_nonneg _) zero_le_one, ENNReal.ofReal_one],
      lintegral_add_right _ measurable_const, ih, lintegral_const, one_mul, measure_univ,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Nat.cast_nonneg r) zero_le_one, Nat.cast_add,
      Nat.cast_one]

private lemma prob_frontTime_abs_ge_le {b₀ step : ℤ} (hstep : step ≠ 0) (r : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    (neuronGraphicalMeasure ℤ).real {ω | δ ≤ |frontTime ω b₀ step r - (r : ℝ)|} ≤
      (r : ℝ) / δ ^ 2 := by
  let μ := neuronGraphicalMeasure ℤ
  have hf : Measurable fun ω : NeuronClockSample ℤ ↦
      ENNReal.ofReal ((frontTime ω b₀ step r - (r : ℝ)) ^ 2) := ENNReal.measurable_ofReal.comp
    (((measurable_frontTime b₀ step r).sub measurable_const).pow_const 2)
  have hmarkov : ENNReal.ofReal (δ ^ 2) * μ {ω | δ ≤ |frontTime ω b₀ step r - (r : ℝ)|} ≤
      ENNReal.ofReal (r : ℝ) :=
    (mul_le_mul_right (measure_mono fun _ hω ↦ ENNReal.ofReal_le_ofReal
      ((pow_le_pow_left₀ hδ.le hω 2).trans_eq (sq_abs _))) _).trans
      ((mul_meas_ge_le_lintegral₀ hf.aemeasurable _).trans_eq (lintegral_sq_sub_frontTime hstep r))
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg δ),
    ENNReal.toReal_ofReal (Nat.cast_nonneg r)] at htoReal
  exact (le_div_iff₀' (sq_pos_of_pos hδ)).mpr htoReal

private lemma prob_frontTime_gt_le {b₀ step : ℤ} (hstep : step ≠ 0) (r : ℕ) {T : ℝ}
    (hT : (r : ℝ) < T) :
    (neuronGraphicalMeasure ℤ).real {ω | T < frontTime ω b₀ step r} ≤ (r : ℝ) / (T - (r : ℝ)) ^ 2 :=
  (measureReal_mono (show {ω | T < frontTime ω b₀ step r} ⊆
      {ω | T - (r : ℝ) ≤ |frontTime ω b₀ step r - (r : ℝ)|} from fun _ (hω : T < _) ↦
    (by linarith : T - (r : ℝ) ≤ _).trans (le_abs_self _)) (measure_ne_top _ _)).trans
    (prob_frontTime_abs_ge_le hstep r (sub_pos.mpr hT))

private lemma prob_frontTime_le_le {b₀ step : ℤ} (hstep : step ≠ 0) (r : ℕ) {T : ℝ}
    (hT : T < (r : ℝ)) :
    (neuronGraphicalMeasure ℤ).real {ω | frontTime ω b₀ step r ≤ T} ≤ (r : ℝ) / ((r : ℝ) - T) ^ 2 :=
  (measureReal_mono (show {ω | frontTime ω b₀ step r ≤ T} ⊆
      {ω | (r : ℝ) - T ≤ |frontTime ω b₀ step r - (r : ℝ)|} from fun _ (hω : _ ≤ T) ↦
    (by linarith : (r : ℝ) - T ≤ -(_ - (r : ℝ))).trans (neg_le_abs _)) (measure_ne_top _ _)).trans
    (prob_frontTime_abs_ge_le hstep r (sub_pos.mpr hT))

private lemma poissonStreamMeasure_real_eval0_Ioi {c : ℝ} (hc : 0 ≤ c) :
    poissonStreamMeasure.real {w : ℕ → ℝ | c < w 0} = Real.exp (-c) := by
  have heq : {w : ℕ → ℝ | c < w 0} = (fun w : ℕ → ℝ ↦ w 0) ⁻¹' Set.Ioi c := rfl
  rw [heq, measureReal_def, (measurePreserving_eval_poissonStreamMeasure 0).measure_preimage
    measurableSet_Ioi.nullMeasurableSet, ← measureReal_def, measureReal_Ioi_expMeasure one_pos c,
    ite_eq_left hc, one_mul]

private lemma poissonStreamMeasure_eval0_Ioo_pos {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    0 < poissonStreamMeasure {w : ℕ → ℝ | u < w 0 ∧ w 0 < v} := by
  have heq : {w : ℕ → ℝ | u < w 0 ∧ w 0 < v} = (fun w : ℕ → ℝ ↦ w 0) ⁻¹' Set.Ioo u v := rfl
  rw [heq, (measurePreserving_eval_poissonStreamMeasure 0).measure_preimage
    measurableSet_Ioo.nullMeasurableSet]
  have hsum : (expMeasure 1) (Set.Ioi u) =
      (expMeasure 1) (Set.Ioo u v) + (expMeasure 1) (Set.Ioi v) := by
    rw [show Set.Ioi u = Set.Ioo u v ∪ Set.Ici v by
        ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
        exact ⟨fun h ↦ if hxv : x < v then .inl ⟨h, hxv⟩ else .inr (not_lt.mp hxv),
          fun h ↦ h.elim (·.1) huv.trans_le⟩,
      measure_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioo u v) (h2 : _ ∈ Set.Ici v) ↦
        not_le.mpr h1.2 h2) measurableSet_Ici,
      show Set.Ici v = {v} ∪ Set.Ioi v by ext x; simp [le_iff_eq_or_lt],
      measure_union (Set.disjoint_singleton_left.mpr (lt_irrefl v)) measurableSet_Ioi,
      measure_singleton, zero_add]
  have hlt : (expMeasure 1) (Set.Ioi v) < (expMeasure 1) (Set.Ioi u) := by
    rw [measure_Ioi_expMeasure one_pos v, measure_Ioi_expMeasure one_pos u,
      ite_eq_left (hu.trans huv.le), ite_eq_left hu, one_mul, one_mul]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos (-u))).mpr (Real.exp_lt_exp.mpr (by linarith))
  by_contra h0; rw [le_antisymm (not_lt.mp h0) bot_le, zero_add] at hsum; exact hlt.ne hsum.symm

/-! ### Part 4: One-Dependent Percolation Coupling and Local Survival on `ℤ` -/

private def iterNeuronRestart (γ T : ℝ) (k : ℕ) (ω : NeuronClockSample ℤ) : NeuronClockSample ℤ :=
  (neuronRestart γ T)^[k] ω

private def neuronSlab (γ T : ℝ) (k : ℕ) (ω : NeuronClockSample ℤ) : NeuronClockSample ℤ :=
  neuronBefore γ T (iterNeuronRestart γ T k ω)

private lemma measurePreserving_iterNeuronRestart (γ T : ℝ) (k : ℕ) :
    MeasurePreserving (iterNeuronRestart γ T k)
      (neuronGraphicalMeasure ℤ) (neuronGraphicalMeasure ℤ) := by
  induction k with
  | zero => exact MeasurePreserving.id _
  | succ k ih =>
    rw [show iterNeuronRestart γ T (k + 1) = neuronRestart γ T ∘ iterNeuronRestart γ T k from
      funext fun ω ↦ Function.iterate_succ_apply' _ k ω]
    exact (measurePreserving_neuronRestart (V := ℤ) γ T).comp ih

private lemma measurable_neuronSlab (γ T : ℝ) (k : ℕ) : Measurable (neuronSlab γ T k) :=
  (measurable_neuronBefore γ T).comp (measurePreserving_iterNeuronRestart γ T k).measurable

private lemma iIndepFun_neuronSlab (γ T : ℝ) :
    iIndepFun (fun k ↦ neuronSlab γ T k) (neuronGraphicalMeasure ℤ) := by
  let μ := neuronGraphicalMeasure ℤ; rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  have hrec : ∀ (n : ℕ) (S : Finset ℕ) (sets : ℕ → Set (NeuronClockSample ℤ)),
      (∀ i ∈ S, MeasurableSet (sets i)) → (∀ i ∈ S, i < n) →
      μ (⋂ i ∈ S, neuronSlab γ T i ⁻¹' sets i) = ∏ i ∈ S, μ (neuronSlab γ T i ⁻¹' sets i) := by
    intro n; induction n with
    | zero =>
      intro S _ _ hS
      rw [Finset.eq_empty_of_forall_notMem fun i hi ↦ Nat.not_lt_zero i (hS i hi)]; simp [μ]
    | succ n ih =>
      intro S sets hsets hS
      classical
      let S' : Finset ℕ := (S.erase 0).image (· - 1)
      have hS'_mem {j : ℕ} (hj : j ∈ S') : j + 1 ∈ S := by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        have hi' := Finset.mem_erase.mp hi; rw [show i - 1 + 1 = i by omega]; exact hi'.2
      let A := if 0 ∈ S then sets 0 else Set.univ
      let B := ⋂ j ∈ S', neuronSlab γ T j ⁻¹' sets (j + 1)
      have hA : MeasurableSet A := by
        dsimp [A]; split_ifs with h0 <;> [exact hsets 0 h0; exact .univ]
      have hB : MeasurableSet B := MeasurableSet.biInter S'.countable_toSet fun j hj ↦
        measurable_neuronSlab γ T j (hsets (j + 1) (hS'_mem hj))
      have hstep (j : ℕ) (ω) :
          neuronSlab γ T (j + 1) ω = neuronSlab γ T j (neuronRestart γ T ω) := by
        simp only [neuronSlab, iterNeuronRestart, Function.iterate_succ_apply]
      have hinter : (⋂ i ∈ S, neuronSlab γ T i ⁻¹' sets i) =
          (neuronBefore γ T ⁻¹' A) ∩ (neuronRestart γ T ⁻¹' B) := by
        ext ω; simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, B]
        refine ⟨fun h ↦ ⟨by dsimp [A]; split_ifs with h0 <;> [exact h 0 h0; trivial],
          fun j hj ↦ by rw [← hstep]; exact h (j + 1) (hS'_mem hj)⟩, fun ⟨h1, h2⟩ i hi ↦ ?_⟩
        by_cases hi0 : i = 0
        · subst hi0; dsimp only [A] at h1; rwa [ite_eq_left hi] at h1
        · have h' := h2 (i - 1) (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi0, hi⟩, rfl⟩)
          rw [show i = i - 1 + 1 by omega, hstep]; exact h'
      have hmp := measurePreserving_neuronRestart (V := ℤ) γ T
      have hprod' : ∏ j ∈ S', μ (neuronSlab γ T j ⁻¹' sets (j + 1)) =
          ∏ i ∈ S.erase 0, μ (neuronSlab γ T i ⁻¹' sets i) :=
        (Finset.prod_image fun a ha b hb _ ↦ by
          have := (Finset.mem_erase.mp ha).1; have := (Finset.mem_erase.mp hb).1; omega).trans
          (Finset.prod_congr rfl fun i hi ↦ by
            have hi' := Finset.mem_erase.mp hi; have heq : i - 1 + 1 = i := by omega
            rw [heq, ← hmp.measure_preimage
              (measurable_neuronSlab γ T (i - 1) (hsets i hi'.2)).nullMeasurableSet]
            congr 1; ext ω; simp only [Set.mem_preimage]; rw [← hstep, heq])
      rw [hinter, (indepFun_neuronBefore_neuronRestart γ T).measure_inter_preimage_eq_mul A B hA hB,
        hmp.measure_preimage hB.nullMeasurableSet,
        ih S' (fun j ↦ sets (j + 1)) (fun j hj ↦ hsets (j + 1) (hS'_mem hj))
          (fun j hj ↦ by have := hS (j + 1) (hS'_mem hj); omega), hprod']
      by_cases h0 : 0 ∈ S
      · dsimp only [A]; rw [ite_eq_left h0, ← Finset.mul_prod_erase S _ h0]; rfl
      · dsimp only [A]; rw [ite_eq_right h0, Set.preimage_univ, measure_univ, one_mul,
          Finset.erase_eq_of_notMem h0]
  exact fun S sets hsets ↦ hrec (S.sup id + 1) S sets hsets fun _ hi ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)

private def blockCoordSet (N : ℕ) (m : ℤ) : Set (NeuronClockIndex ℤ) :=
  {c | (∃ i ∈ spatialBox N m, c = .inl i) ∨ (∃ i ∈ spatialBox N m, c = .inr (i, 0))}

private lemma blockCoordSet_disjoint {N : ℕ} {m₁ m₂ : ℤ} (hsep : m₁ + 4 ≤ m₂) :
    Disjoint (blockCoordSet N m₁) (blockCoordSet N m₂) := Set.disjoint_left.mpr fun _ hc1 hc2 ↦ by
  rcases hc1 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> rcases hc2 with ⟨j, hj, heq⟩ | ⟨j, hj, heq⟩ <;>
    cases heq <;> (rw [mem_spatialBox_iff] at hi hj; nlinarith)

private def blockPred (N : ℕ) (γ : ℝ) (m : ℤ) (sω : NeuronClockSample ℤ) : Bool := by
  classical
  let T : ℝ := (5 / 2 : ℝ) * (N : ℝ)
  exact decide ((∀ i ∈ spatialBox N m, γ * T < sω (.inr (i, 0)) 0) ∧
    frontTime sω (2 * m * (N : ℤ) + (N : ℤ) - 1) 1 (2 * N + 1) ≤ T ∧
    frontTime sω (2 * m * (N : ℤ) - (N : ℤ) + 1) (-1) (2 * N + 1) ≤ T ∧
    T < frontTime sω (2 * m * (N : ℤ) + (N : ℤ)) 1 (3 * N - 2) ∧
    T < frontTime sω (2 * m * (N : ℤ) - (N : ℤ)) (-1) (3 * N - 2) ∧
    sω (.inl (2 * m * (N : ℤ) + 1)) 0 ≤ T)

private def blockOpen (N : ℕ) (γ : ℝ) (z : ℤ × ℕ) (ω : NeuronClockSample ℤ) : Bool :=
  blockPred N γ z.1 (neuronSlab γ ((5 / 2 : ℝ) * (N : ℝ)) z.2 ω)

private lemma blockPred_factors {N : ℕ} (hN : 8 ≤ N) (γ : ℝ) (m : ℤ) :
    ∃ f : (blockCoordSet N m → ℕ → ℝ) → Bool,
      Measurable f ∧ ∀ sω : NeuronClockSample ℤ, blockPred N γ m sω = f (fun i ↦ sω i.1) := by
  classical
  let T : ℝ := (5 / 2 : ℝ) * (N : ℝ); let S := blockCoordSet N m
  have hin (x : ℤ) (h1 : 2 * m * (N : ℤ) - 4 * (N : ℤ) < x)
      (h2 : x < 2 * m * (N : ℤ) + 4 * (N : ℤ)) : (.inl x : NeuronClockIndex ℤ) ∈ S :=
    .inl ⟨x, mem_spatialBox_iff.mpr ⟨h1, h2⟩, rfl⟩
  obtain ⟨f2, hf2, h2⟩ := frontTime_factors_of_subset (S := S) (2 * m * N + N - 1) 1 (2 * N + 1)
    fun j hj ↦ hin _ (by omega) (by omega)
  obtain ⟨f4, hf4, h4⟩ := frontTime_factors_of_subset (S := S) (2 * m * N - N + 1) (-1) (2 * N + 1)
    fun j hj ↦ hin _ (by omega) (by omega)
  obtain ⟨f6, hf6, h6⟩ := frontTime_factors_of_subset (S := S) (2 * m * N + N) 1 (3 * N - 2)
    fun j hj ↦ hin _ (by omega) (by omega)
  obtain ⟨f7, hf7, h7⟩ := frontTime_factors_of_subset (S := S) (2 * m * N - N) (-1) (3 * N - 2)
    fun j hj ↦ hin _ (by omega) (by omega)
  let c8 : S := ⟨.inl (2 * m * (N : ℤ) + 1), hin _ (by omega) (by omega)⟩
  let P : (S → ℕ → ℝ) → Prop := fun u ↦
    (∀ i : spatialBox N m, γ * T < u ⟨.inr (i.1, 0), .inr ⟨i.1, i.2, rfl⟩⟩ 0) ∧
    f2 u ≤ T ∧ f4 u ≤ T ∧ T < f6 u ∧ T < f7 u ∧ u c8 0 ≤ T
  have h1m : MeasurableSet {u : S → ℕ → ℝ |
      ∀ i : spatialBox N m, γ * T < u ⟨.inr (i.1, 0), .inr ⟨i.1, i.2, rfl⟩⟩ 0} := by
    rw [show {u : S → ℕ → ℝ | _} =
      ⋂ i : spatialBox N m, {u | γ * T < u ⟨.inr (i.1, 0), .inr ⟨i.1, i.2, rfl⟩⟩ 0} by ext; simp]
    exact MeasurableSet.iInter fun _ ↦
      measurableSet_lt measurable_const ((measurable_pi_apply 0).comp (measurable_pi_apply _))
  have hP : MeasurableSet {u : S → ℕ → ℝ | P u} :=
    h1m.inter ((measurableSet_le hf2 measurable_const).inter
      ((measurableSet_le hf4 measurable_const).inter ((measurableSet_lt measurable_const hf6).inter
      ((measurableSet_lt measurable_const hf7).inter
      (measurableSet_le ((measurable_pi_apply 0).comp (measurable_pi_apply c8))
        measurable_const)))))
  refine ⟨fun u ↦ decide (P u), measurable_to_countable fun u₀ ↦ ?_, fun sω ↦ ?_⟩
  · by_cases h : P u₀ <;> [convert hP using 1; convert hP.compl using 1] <;>
      ext u <;> (simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
        decide_eq_decide, h, iff_true, iff_false]; rfl)
  · simp only [blockPred, T, P, decide_eq_decide, h2, h4, h6, h7, c8]
    exact ⟨fun ⟨h1, r⟩ ↦ ⟨fun i ↦ h1 i.1 i.2, r⟩, fun ⟨h1, r⟩ ↦ ⟨fun i hi ↦ h1 ⟨i, hi⟩, r⟩⟩

private lemma measurable_blockPred {N : ℕ} (hN : 8 ≤ N) (γ : ℝ) (m : ℤ) :
    Measurable (blockPred N γ m) := by
  obtain ⟨f, hf, heq⟩ := blockPred_factors hN γ m
  rw [show blockPred N γ m = fun sω ↦ f (fun i ↦ sω i.1) from funext heq]
  exact hf.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)

private lemma measurable_blockOpen {N : ℕ} (hN : 8 ≤ N) (γ : ℝ) (z : ℤ × ℕ) :
    Measurable (blockOpen N γ z) :=
  (measurable_blockPred hN γ z.1).comp (measurable_neuronSlab γ ((5 / 2 : ℝ) * (N : ℝ)) z.2)

private lemma isRowwiseOneDependentParity_blockOpen {N : ℕ} (hN : 8 ≤ N) (γ : ℝ) :
    IsRowwiseOneDependentParity (neuronGraphicalMeasure ℤ) (blockOpen N γ) := by
  let T : ℝ := (5 / 2 : ℝ) * (N : ℝ); let μ := neuronGraphicalMeasure ℤ
  rw [isRowwiseOneDependentParity_def]
  refine ⟨(iIndepFun_neuronSlab γ T).comp (fun _ sω m ↦ blockPred N γ m sω)
    (fun _ ↦ measurable_pi_iff.mpr fun m ↦ measurable_blockPred hN γ m), fun k m₀ j ↦ ?_⟩
  let S₂ := blockCoordSet N (m₀ + 2 * (j : ℤ))
  let S₁ := ⋃ i : Fin (j - 1), blockCoordSet N (m₀ + 2 * (i.1 : ℤ))
  have hdisj : Disjoint S₂ S₁ :=
    Set.disjoint_iUnion_right.mpr fun i ↦ (blockCoordSet_disjoint (by have := i.2; omega)).symm
  let tr : NeuronClockIndex ℤ → (ℕ → ℝ) → ℕ → ℝ
    | .inl _ => streamBefore T.toNNReal | .inr _ => streamBefore (γ * T).toNNReal
  have htr (c : NeuronClockIndex ℤ) : Measurable (tr c) := by
    rcases c with _ | ⟨_, _⟩ <;> exact measurable_streamBefore _
  obtain ⟨f₂, hf₂, hfeq₂⟩ := blockPred_factors hN γ (m₀ + 2 * (j : ℤ))
  have hfac₁ (i : Fin (j - 1)) : ∃ f : (S₁ → ℕ → ℝ) → Bool, Measurable f ∧
      ∀ sω : NeuronClockSample ℤ, blockPred N γ (m₀ + 2 * (i.1 : ℤ)) sω = f (fun c ↦ sω c.1) := by
    obtain ⟨f, hf, hfeq⟩ := blockPred_factors hN γ (m₀ + 2 * (i.1 : ℤ))
    exact ⟨fun u ↦ f (fun c ↦ u ⟨c.1, Set.mem_iUnion.mpr ⟨i, c.2⟩⟩),
      hf.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _), hfeq⟩
  choose g hg hgeq using hfac₁
  let X₁ := fun ω ↦ blockPred N γ (m₀ + 2 * (j : ℤ)) (neuronBefore γ T ω)
  let X₂ := fun ω (i : Fin (j - 1)) ↦ blockPred N γ (m₀ + 2 * (i.1 : ℤ)) (neuronBefore γ T ω)
  have hind0 : IndepFun X₁ X₂ μ := by
    convert (indepFun_neuronGraphicalMeasure_restrict hdisj).comp
      (hf₂.comp (measurable_pi_iff.mpr fun c ↦ (htr c.1).comp (measurable_pi_apply c)))
      (measurable_pi_iff.mpr fun i ↦
        (hg i).comp (measurable_pi_iff.mpr fun c ↦ (htr c.1).comp (measurable_pi_apply c))) using 1
    · funext ω; dsimp only [X₁]; rw [hfeq₂]; congr 1; funext c
      rcases c with ⟨_ | ⟨_, _⟩, _⟩ <;> rfl
    · funext ω i; dsimp only [X₂]; rw [hgeq i]; congr 1; funext c
      rcases c with ⟨_ | ⟨_, _⟩, _⟩ <;> rfl
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind0 ⊢
  intro s t hs ht; have hmp := measurePreserving_iterNeuronRestart γ T k
  have hm1 : Measurable X₁ := (measurable_blockPred hN γ _).comp (measurable_neuronBefore γ T)
  have hm2 : Measurable X₂ :=
    measurable_pi_iff.mpr fun _ ↦ (measurable_blockPred hN γ _).comp (measurable_neuronBefore γ T)
  change μ (iterNeuronRestart γ T k ⁻¹' (X₁ ⁻¹' s ∩ X₂ ⁻¹' t)) =
    μ (iterNeuronRestart γ T k ⁻¹' (X₁ ⁻¹' s)) * μ (iterNeuronRestart γ T k ⁻¹' (X₂ ⁻¹' t))
  rw [hmp.measure_preimage ((hm1 hs).inter (hm2 ht)).nullMeasurableSet, hind0 s t hs ht,
    hmp.measure_preimage (hm1 hs).nullMeasurableSet,
    hmp.measure_preimage (hm2 ht).nullMeasurableSet]

private lemma frontTime_comap_shift (ω : NeuronClockSample ℤ) (c b₀ step : ℤ) (r : ℕ) :
    frontTime (comapNeuronSample (fun x ↦ x + c) ω) b₀ step r = frontTime ω (b₀ + c) step r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [frontTime_succ, frontTime_succ, ih, comapNeuronSample_inl]
    congr 2
    rw [show b₀ + (r : ℤ) * step + c = (b₀ + c) + (r : ℤ) * step by ring]

private lemma blockPred_comap_shift (N : ℕ) (γ : ℝ) (m : ℤ) (ω : NeuronClockSample ℤ) :
    blockPred N γ m ω = blockPred N γ 0 (comapNeuronSample (fun x ↦ x + 2 * m * (N : ℤ)) ω) := by
  classical
  simp only [blockPred, decide_eq_decide, frontTime_comap_shift, comapNeuronSample_inl,
    comapNeuronSample_inr, mul_zero, zero_mul]
  have h1 : (∀ i ∈ spatialBox N m, γ * ((5 / 2 : ℝ) * (N : ℝ)) < ω (.inr (i, 0)) 0) ↔
      ∀ i ∈ spatialBox N 0, γ * ((5 / 2 : ℝ) * (N : ℝ)) < ω (.inr (i + 2 * m * (N : ℤ), 0)) 0 :=
    ⟨fun h i hi ↦ h (i + 2 * m * N) (by rw [mem_spatialBox_iff] at hi ⊢; omega),
     fun h i hi ↦ by
       simpa [sub_add_cancel] using h (i - 2 * m * N)
         (by rw [mem_spatialBox_iff] at hi ⊢; omega)⟩
  simp only [h1, show (0 : ℤ) + (N : ℤ) - 1 + 2 * m * (N : ℤ) = 2 * m * (N : ℤ) + (N : ℤ) - 1 by
      ring, show (0 : ℤ) + (N : ℤ) + 2 * m * (N : ℤ) = 2 * m * (N : ℤ) + (N : ℤ) by ring,
    show (0 : ℤ) - (N : ℤ) + 1 + 2 * m * (N : ℤ) = 2 * m * (N : ℤ) - (N : ℤ) + 1 by ring,
    show (0 : ℤ) - (N : ℤ) + 2 * m * (N : ℤ) = 2 * m * (N : ℤ) - (N : ℤ) by ring,
    show (0 : ℤ) + 1 + 2 * m * (N : ℤ) = 2 * m * (N : ℤ) + 1 by ring]

private lemma blockPred_neuronBefore_eq {N : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (m : ℤ)
    {ω : NeuronClockSample ℤ}
    (hlim : ∀ c : NeuronClockIndex ℤ, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop) :
    blockPred N γ m (neuronBefore γ ((5 / 2 : ℝ) * (N : ℝ)) ω) = blockPred N γ m ω := by
  classical
  have hT : (0 : ℝ) ≤ (5 / 2 : ℝ) * (N : ℝ) := by positivity
  have h1 : (∀ i ∈ spatialBox N m,
      γ * ((5 / 2 : ℝ) * (N : ℝ)) < (neuronBefore γ ((5 / 2 : ℝ) * (N : ℝ)) ω) (.inr (i, 0)) 0) ↔
      ∀ i ∈ spatialBox N m, γ * ((5 / 2 : ℝ) * (N : ℝ)) < ω (.inr (i, 0)) 0 :=
    forall₂_congr fun _ _ ↦ by
      rw [neuronBefore_inr]; exact streamBefore_zero_gt_iff (mul_nonneg hγ hT) (hlim _)
  have h8 : (neuronBefore γ ((5 / 2 : ℝ) * (N : ℝ)) ω) (.inl (2 * m * (N : ℤ) + 1)) 0 ≤
      (5 / 2 : ℝ) * (N : ℝ) ↔ ω (.inl (2 * m * (N : ℤ) + 1)) 0 ≤ (5 / 2 : ℝ) * (N : ℝ) := by
    rw [← not_lt, ← not_lt, neuronBefore_inl, streamBefore_zero_gt_iff hT (hlim _)]
  have hlt (b₀ step : ℤ) (r : ℕ) :
      ((5 / 2 : ℝ) * (N : ℝ) < frontTime (neuronBefore γ ((5 / 2 : ℝ) * (N : ℝ)) ω) b₀ step r) ↔
      ((5 / 2 : ℝ) * (N : ℝ) < frontTime ω b₀ step r) := by
    rw [← not_le, ← not_le, (frontTime_neuronBefore_le_iff hT hlim b₀ step r).1]
  simp only [blockPred, h1, h8, hlt, (frontTime_neuronBefore_le_iff hT hlim _ _ _).1]

private def blockScaleN : ℕ := 10 ^ 9

private def blockGamma0 : ℝ :=
  (1 - 1023 / 1024 : ℝ) ^ 2 / (2 * (8 * (blockScaleN : ℝ)) * ((5 / 2 : ℝ) * (blockScaleN : ℝ)))

private lemma blockGamma0_pos : 0 < blockGamma0 := by unfold blockGamma0 blockScaleN; positivity

private lemma prob_blockOpen_false_le (m : ℤ) (k : ℕ) :
    (neuronGraphicalMeasure ℤ).real {ω | blockOpen blockScaleN blockGamma0 (m, k) ω = false} ≤
      (1 - 1023 / 1024 : ℝ) ^ 2 := by
  let N := blockScaleN; let γ := blockGamma0; let T : ℝ := (5 / 2 : ℝ) * (N : ℝ)
  let μ := neuronGraphicalMeasure ℤ; have hN : 8 ≤ N := by decide
  have hγ : 0 < γ := blockGamma0_pos; have hT : 0 ≤ T := by positivity
  have hred : μ.real {ω | blockOpen N γ (m, k) ω = false} =
      μ.real {ω | blockPred N γ 0 ω = false} := by
    let S_pre : Set (NeuronClockSample ℤ) :=
      {ω | blockPred N γ m (neuronBefore γ T ω) = false}
    have hS_pre : MeasurableSet S_pre :=
      ((measurable_blockPred hN γ m).comp (measurable_neuronBefore γ T))
        (measurableSet_singleton false)
    change μ.real (iterNeuronRestart γ T k ⁻¹' S_pre) = _
    have hae_pre : S_pre =ᵐ[μ] {ω | blockPred N γ m ω = false} :=
      ae_nonexplosive_neuronGraphicalMeasure.mono fun ω hlim ↦ by
        dsimp only [S_pre, Set.mem_ofPred_eq, T]
        rw [blockPred_neuronBefore_eq hγ.le m hlim]
    let S_zero : Set (NeuronClockSample ℤ) := {ω | blockPred N γ 0 ω = false}
    have hS_zero : MeasurableSet S_zero :=
      (measurable_blockPred hN γ 0) (measurableSet_singleton false)
    rw [measureReal_def,
      (measurePreserving_iterNeuronRestart γ T k).measure_preimage hS_pre.nullMeasurableSet,
      ← measureReal_def, measureReal_congr hae_pre,
      show {ω | blockPred N γ m ω = false} =
          comapNeuronSample (fun x ↦ x + 2 * m * (N : ℤ)) ⁻¹' S_zero by
        ext ω; exact Iff.of_eq (congrArg (· = false) (blockPred_comap_shift N γ m ω)),
      measureReal_def,
      (measurePreserving_comapNeuronSample (add_left_injective _)).measure_preimage
        hS_zero.nullMeasurableSet,
      ← measureReal_def]
  rw [hred]
  let E1 := ⋃ i ∈ spatialBox N 0, {ω : NeuronClockSample ℤ | ω (.inr (i, 0)) 0 ≤ γ * T}
  let E2 := {ω : NeuronClockSample ℤ | T < frontTime ω ((N : ℤ) - 1) 1 (2 * N + 1)}
  let E4 := {ω : NeuronClockSample ℤ | T < frontTime ω (-(N : ℤ) + 1) (-1) (2 * N + 1)}
  let E6 := {ω : NeuronClockSample ℤ | frontTime ω (N : ℤ) 1 (3 * N - 2) ≤ T}
  let E7 := {ω : NeuronClockSample ℤ | frontTime ω (-(N : ℤ)) (-1) (3 * N - 2) ≤ T}
  let E8 := {ω : NeuronClockSample ℤ | T < ω (.inl 1) 0}
  have hunion : μ.real {ω | blockPred N γ 0 ω = false} ≤
      μ.real E1 + μ.real E2 + μ.real E4 + μ.real E6 + μ.real E7 + μ.real E8 :=
    (measureReal_mono (show _ ⊆ E1 ∪ E2 ∪ E4 ∪ E6 ∪ E7 ∪ E8 from fun _ hω ↦ by
      simp only [Set.mem_ofPred_eq, blockPred, decide_eq_false_iff_not, not_and_or, not_forall,
        not_lt, not_le, mul_zero, zero_mul, zero_add, zero_sub] at hω
      rcases hω with ⟨_, hi, hle⟩ | h | h | h | h | h
      · exact .inl (.inl (.inl (.inl (.inl (Set.mem_biUnion hi hle)))))
      · exact .inl (.inl (.inl (.inl (.inr h))))
      · exact .inl (.inl (.inl (.inr h)))
      · exact .inl (.inl (.inr h))
      · exact .inl (.inr h)
      · exact .inr h) (measure_ne_top _ _)).trans (by
      linarith [measureReal_union_le (μ := μ) (E1 ∪ E2 ∪ E4 ∪ E6 ∪ E7) E8,
        measureReal_union_le (μ := μ) (E1 ∪ E2 ∪ E4 ∪ E6) E7,
        measureReal_union_le (μ := μ) (E1 ∪ E2 ∪ E4) E6,
        measureReal_union_le (μ := μ) (E1 ∪ E2) E4, measureReal_union_le (μ := μ) E1 E2])
  have hgt_coord (c : NeuronClockIndex ℤ) {r : ℝ} (hr : 0 ≤ r) :
      μ.real {ω | r < ω c 0} = Real.exp (-r) := by
    rw [measureReal_def, ← poissonStreamMeasure_real_eval0_Ioi hr, measureReal_def]
    have hmp : MeasurePreserving (fun ω : NeuronClockSample ℤ ↦ ω c) μ poissonStreamMeasure := by
      dsimp only [μ]; rw [neuronGraphicalMeasure_def]; exact measurePreserving_eval_infinitePi _ c
    exact congrArg ENNReal.toReal (hmp.measure_preimage
      (measurableSet_lt measurable_const (measurable_pi_apply 0)).nullMeasurableSet)
  have hE1 : μ.real E1 ≤ (1 - 1023 / 1024 : ℝ) ^ 2 / 2 := by
    have hterm (i : ℤ) (_ : i ∈ spatialBox N 0) :
        μ.real {ω | ω (.inr (i, 0)) 0 ≤ γ * T} ≤ γ * T := by
      have hms : MeasurableSet {ω : NeuronClockSample ℤ | γ * T < ω (.inr (i, 0)) 0} :=
        measurableSet_lt measurable_const
          ((measurable_pi_apply 0).comp (measurable_pi_apply (Sum.inr (i, 0))))
      rw [show {ω : NeuronClockSample ℤ | ω (.inr (i, 0)) 0 ≤ γ * T} =
          {ω : NeuronClockSample ℤ | γ * T < ω (.inr (i, 0)) 0}ᶜ by ext ω; simp [not_lt],
        probReal_compl_eq_one_sub hms, hgt_coord (.inr (i, 0)) (mul_nonneg hγ.le hT)]
      linarith [Real.add_one_le_exp (-(γ * T))]
    have hcard : ((spatialBox N 0).card : ℝ) ≤ 8 * (N : ℝ) := by
      exact_mod_cast (show (spatialBox N 0).card ≤ 8 * N by
        rw [spatialBox_def, Int.card_Ioo]; omega)
    calc μ.real E1 ≤ ((spatialBox N 0).card : ℝ) * (γ * T) :=
          ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum hterm)).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (8 * (N : ℝ)) * (γ * T) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hγ.le hT)
      _ = (1 - 1023 / 1024 : ℝ) ^ 2 / 2 := by dsimp [γ, T, N, blockGamma0, blockScaleN]; norm_num
  have hT1 : ((2 * N + 1 : ℕ) : ℝ) < T := by dsimp only [T, N, blockScaleN]; norm_num
  have hT2 : T < ((3 * N - 2 : ℕ) : ℝ) := by dsimp only [T, N, blockScaleN]; norm_num
  have hE2 := prob_frontTime_gt_le (b₀ := (N : ℤ) - 1) (step := 1) one_ne_zero (2 * N + 1) hT1
  have hE4 := prob_frontTime_gt_le (b₀ := -(N : ℤ) + 1) (step := -1) (by decide) (2 * N + 1) hT1
  have hE6 := prob_frontTime_le_le (b₀ := (N : ℤ)) (step := 1) one_ne_zero (3 * N - 2) hT2
  have hE7 := prob_frontTime_le_le (b₀ := -(N : ℤ)) (step := -1) (by decide) (3 * N - 2) hT2
  have hE8 : μ.real E8 ≤ 1 / (N : ℝ) := by
    rw [hgt_coord (.inl 1) hT, Real.exp_neg]
    exact (inv_eq_one_div _).le.trans (one_div_le_one_div_of_le
      (by dsimp only [N, blockScaleN]; positivity)
      (by have := Real.add_one_le_exp T; dsimp only [T, N, blockScaleN] at this ⊢; linarith))
  have hnum : 2 * (((2 * N + 1 : ℕ) : ℝ) / (T - ((2 * N + 1 : ℕ) : ℝ)) ^ 2) +
      2 * (((3 * N - 2 : ℕ) : ℝ) / (((3 * N - 2 : ℕ) : ℝ) - T) ^ 2) + 1 / (N : ℝ) ≤
      (1 - 1023 / 1024 : ℝ) ^ 2 / 2 := by dsimp only [T, N, blockScaleN]; norm_num
  linarith

private lemma ae_etaBoxProcess_le_etaProcess (γ : ℝ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure ℤ), ∀ (W : Finset ℤ) (η : NeuronConfig ℤ) (t : ℝ),
      (∀ i, η i ≤ 1) → η.support ⊆ W →
      etaBoxProcess intGraph γ W η ω t ≤ etaProcess intGraph γ η ω t := by
  filter_upwards [ae_forall_eventually_etaBoxProcess_eq_etaProcess intGraph intGraph_degree_le γ]
    with ω hstab W η t h1 hsupp
  obtain ⟨N₁, hN₁⟩ := hstab η t; obtain ⟨N₂, hN₂⟩ := exists_subset_canonExhaustion W
  rw [← hN₁ (max N₁ N₂) (le_max_left N₁ N₂) t le_rfl]
  exact etaBoxProcess_mono_box intGraph γ
    (hN₂.trans ((canonExhaustion_mono ℤ (le_max_right N₁ N₂)).trans Finset.subset_union_left))
    h1 hsupp ω t

private lemma ae_etaProcess_iterNeuronRestart {γ T : ℝ} (hγ : 0 ≤ γ) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure ℤ), ∀ (k : ℕ) (q : ℚ), 0 ≤ (q : ℝ) → ∀ η : NeuronConfig ℤ,
      etaProcess intGraph γ η ω ((k : ℝ) * T + (q : ℝ)) =
        etaProcess intGraph γ (etaProcess intGraph γ η ω ((k : ℝ) * T))
          (iterNeuronRestart γ T k ω) (q : ℝ) := by
  rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro q; by_cases hq : 0 ≤ (q : ℝ)
  · induction k with
    | zero => exact ae_of_all _ fun _ _ _ ↦ by simp [iterNeuronRestart, etaProcess_zero]
    | succ k ih =>
      filter_upwards [ae_etaProcess_add_eq_neuronRestart intGraph intGraph_degree_le hγ hT
          (add_nonneg (mul_nonneg (Nat.cast_nonneg k) hT) hq),
        ae_etaProcess_add_eq_neuronRestart intGraph intGraph_degree_le hγ hT
          (mul_nonneg (Nat.cast_nonneg k) hT),
        (measurePreserving_neuronRestart (V := ℤ) γ T).quasiMeasurePreserving.ae ih]
        with ω h1ω h2ω h3ω _ η
      rw [show ((k + 1 : ℕ) : ℝ) * T + (q : ℝ) = T + ((k : ℝ) * T + (q : ℝ)) by push_cast; ring,
        show ((k + 1 : ℕ) : ℝ) * T = T + (k : ℝ) * T by push_cast; ring,
        h1ω η, h2ω η, h3ω hq (etaProcess intGraph γ η ω T)]
      simp only [iterNeuronRestart, Function.iterate_succ_apply]
  · exact ae_of_all _ fun _ h ↦ absurd h hq

private lemma ae_percolation_implies_localSurvival :
    ∀ᵐ ω ∂(neuronGraphicalMeasure ℤ), ∀ η₀ : NeuronConfig ℤ,
      IsGoodInterval (-(blockScaleN : ℤ)) (blockScaleN : ℤ) η₀ →
      (∀ M : ℕ, ∃ n ≥ M,
        HasParityOpenPath (fun x ↦ blockOpen blockScaleN blockGamma0 x ω) (0, 0) (0, 2 * n)) →
      ω ∈ etaLocalSurvivalEvent intGraph blockGamma0 η₀ 0 := by
  let N := blockScaleN; let γ := blockGamma0; let T : ℝ := (5 / 2 : ℝ) * (N : ℝ)
  have hN : 8 ≤ N := by decide
  have hγ : 0 < γ := blockGamma0_pos; have hT : 0 ≤ T := by positivity
  have hTq : ((5 * (N : ℚ) / 2 : ℚ) : ℝ) = T := by dsimp only [T]; push_cast; ring
  have hqmp (k : ℕ) := (measurePreserving_iterNeuronRestart γ T k).quasiMeasurePreserving
  filter_upwards [ae_all_iff.mpr fun k ↦ (hqmp k).ae ae_mem_goodNeuronSample,
    ae_all_iff.mpr fun k ↦ (hqmp k).ae (ae_etaProcess_mono_init intGraph intGraph_degree_le γ),
    ae_all_iff.mpr fun k ↦ (hqmp k).ae (ae_etaBoxProcess_le_etaProcess γ),
    ae_all_iff.mpr fun k ↦
      (hqmp k).ae (ae_rightContinuous_etaProcess intGraph intGraph_degree_le γ),
    ae_etaProcess_iterNeuronRestart hγ.le hT]
    with ω hgood hmono hbox hrc hmarkov η₀ hI0 hperc
  have hpath : ∀ u v : ℤ × ℕ, HasParityOpenPath (fun x ↦ blockOpen N γ x ω) u v →
      IsGoodInterval (2 * u.1 * (N : ℤ) - (N : ℤ)) (2 * u.1 * (N : ℤ) + (N : ℤ))
        (etaProcess intGraph γ η₀ ω ((u.2 : ℝ) * T)) →
      IsGoodInterval (2 * v.1 * (N : ℤ) - (N : ℤ)) (2 * v.1 * (N : ℤ) + (N : ℤ))
        (etaProcess intGraph γ η₀ ω ((v.2 : ℝ) * T)) ∧ blockOpen N γ v ω = true := by
    intro u v hp; induction hp with
    | refl hu => exact fun hIu ↦ ⟨hIu, hu⟩
    | @step u w v hu hstep _ ih =>
      intro hIu
      have hu' : blockPred N γ u.1 (iterNeuronRestart γ T u.2 ω) = true := by
        rwa [← blockPred_neuronBefore_eq hγ.le u.1 (mem_goodNeuronSample_iff.mp (hgood u.2)).2.1]
      simp only [blockPred, decide_eq_true_eq] at hu'; rcases hu' with ⟨h1, h2, h4, h6, h7, _⟩
      let Iu := Finset.Icc (2 * u.1 * (N : ℤ) - (N : ℤ)) (2 * u.1 * (N : ℤ) + (N : ℤ))
      let ξ := etaProcess intGraph γ η₀ ω ((u.2 : ℝ) * T); let ξr := restrictBinary Iu ξ
      obtain ⟨hr1, hrle, hrsupp, hrgood⟩ :=
        restrictBinary_props (2 * u.1 * (N : ℤ) - (N : ℤ)) (2 * u.1 * (N : ℤ) + (N : ℤ)) ξ
      have hle_proc :
          etaBoxProcess intGraph γ (spatialBox N u.1) ξr (iterNeuronRestart γ T u.2 ω) T ≤
          etaProcess intGraph γ η₀ ω (((u.2 + 1 : ℕ) : ℝ) * T) := by
        rw [show etaProcess intGraph γ η₀ ω (((u.2 + 1 : ℕ) : ℝ) * T) =
            etaProcess intGraph γ ξ (iterNeuronRestart γ T u.2 ω) T by
          have := hmarkov u.2 (5 * (N : ℚ) / 2) (by rw [hTq]; exact hT) η₀
          rw [hTq] at this; convert this using 2; push_cast; ring]
        exact (hbox u.2 (spatialBox N u.1) ξr T hr1 (hrsupp.trans fun _ hx ↦ by
          rw [Finset.mem_Icc] at hx; rw [mem_spatialBox_iff]; omega)).trans
          (hmono u.2 hr1 hrle T)
      have hnext := isGoodInterval_mono_config hle_proc
        (etaBoxProcess_block_goodInterval hN u.1 hγ (hgood u.2) hrsupp (hrgood hIu) h1 h2 h4 h6 h7)
      rcases (parityStep_def u w).mp hstep with rfl | rfl <;>
        exact ih (isGoodInterval_subinterval (by dsimp; nlinarith) (by dsimp; nlinarith) hnext)
  rw [mem_etaLocalSurvivalEvent_iff]; intro t₀
  obtain ⟨M, hM⟩ := exists_nat_gt (max t₀ 0 / (2 * T)); obtain ⟨n, hn, hp⟩ := hperc M
  have h2nT : t₀ < ((2 * n : ℕ) : ℝ) * T := by
    have hlt := (div_lt_iff₀ (by dsimp only [T, N, blockScaleN]; positivity)).mp hM
    have : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : (M : ℝ) * (2 * T) ≤ ((2 * n : ℕ) : ℝ) * T := by push_cast; nlinarith
    linarith [le_max_left t₀ 0]
  have ⟨hI2n, hopen⟩ := hpath (0, 0) (0, 2 * n) hp (by simpa [etaProcess_zero] using hI0)
  have h01 := (isGoodInterval_iff _ _ _).mp hI2n 0 (by omega) (by omega)
  rw [zero_add] at h01
  rcases h01 with h0_act | h1_act
  · exact ⟨((2 * n : ℕ) : ℝ) * T, h2nT, h0_act⟩
  · have hopen' : blockPred N γ 0 (iterNeuronRestart γ T (2 * n) ω) = true := by
      rwa [← blockPred_neuronBefore_eq hγ.le 0 (mem_goodNeuronSample_iff.mp (hgood (2 * n))).2.1]
    simp only [blockPred, decide_eq_true_eq, mul_zero, zero_mul, zero_add] at hopen'
    set ωk := iterNeuronRestart γ T (2 * n) ω
    set ξk := etaProcess intGraph γ η₀ ω (((2 * n : ℕ) : ℝ) * T)
    obtain ⟨ht1_pos, _, hbox1⟩ :=
      etaBoxProcess_origin_visit hN hγ (hgood (2 * n)) hopen'.1 hopen'.2.2.2.2.2
    have h1_le (i : ℤ) : unitConfig (1 : ℤ) i ≤ 1 := by rw [unitConfig_apply]; split_ifs <;> omega
    have hproc1 : 1 ≤ etaProcess intGraph γ ξk ωk (ωk (.inl 1) 0) 0 := hbox1.trans
      ((hbox (2 * n) (spatialBox N 0) (unitConfig 1) _ h1_le (by
        rw [support_unitConfig, Finset.singleton_subset_iff, mem_spatialBox_iff]
        omega)).trans (hmono (2 * n) h1_le (fun _ ↦ by
        rw [unitConfig_apply]; split_ifs with h <;> [exact h ▸ h1_act; exact Nat.zero_le _]) _) 0)
    obtain ⟨δ, hδ, hconst⟩ := hrc (2 * n) ξk (ωk (.inl 1) 0) ht1_pos.le
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (ωk (.inl 1) 0) hδ)
    refine ⟨((2 * n : ℕ) : ℝ) * T + (q : ℝ), by linarith, ?_⟩
    rw [hmarkov (2 * n) q (ht1_pos.le.trans hq1.le) η₀, hconst (q : ℝ) ⟨hq1.le, hq2.le⟩]
    exact hproc1

/-- There exists a strictly positive leakage parameter `γ > 0` for which the auxiliary binary
process `etaProcess` on `intGraph` survives locally at the origin with positive probability. -/
theorem exists_gamma_pos_probEtaLocalSurvival_intGraph_pos :
    ∃ γ : ℝ, 0 < γ ∧ 0 < probEtaLocalSurvival intGraph γ 0 := by
  let N := blockScaleN; let γ := blockGamma0; let μ := neuronGraphicalMeasure ℤ
  have hN : 8 ≤ N := by decide
  have hγ : 0 < γ := blockGamma0_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := by dsimp only [N, blockScaleN]; positivity
  refine ⟨γ, hγ, ?_⟩
  let S : Finset (NeuronClockIndex ℤ) :=
    ((Finset.Ioo (-(N : ℤ) - 2) ((N : ℤ) + 2)).image fun i ↦ .inr (i, 0)) ∪
    ((Finset.Icc (-(N : ℤ)) (N : ℤ)).image .inl)
  let F : NeuronClockIndex ℤ → Set (ℕ → ℝ)
    | .inr (_, _) => {w | γ < w 0}
    | .inl i => if i = -(N : ℤ) ∨ i = (N : ℤ) then {w | 1 < w 0}
        else {w | ((i.natAbs : ℝ) / (N : ℝ)) < w 0 ∧ w 0 < ((i.natAbs : ℝ) + 1) / (N : ℝ)}
  have hF_meas : ∀ c ∈ S, MeasurableSet (F c) := fun c _ ↦ by
    rcases c with _ | ⟨_, _⟩
    · dsimp only [F]; split_ifs
      · exact measurableSet_lt measurable_const (measurable_pi_apply 0)
      · exact (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
          (measurableSet_lt (measurable_pi_apply 0) measurable_const)
    · exact measurableSet_lt measurable_const (measurable_pi_apply 0)
  have hIoi_pos {c : ℝ} (hc : 0 ≤ c) : 0 < poissonStreamMeasure {w : ℕ → ℝ | c < w 0} :=
    (ENNReal.toReal_pos_iff.mp (by
      rw [← measureReal_def, poissonStreamMeasure_real_eval0_Ioi hc]; exact Real.exp_pos _)).1
  have hF_pos : ∀ c ∈ S, 0 < poissonStreamMeasure (F c) := fun c _ ↦ by
    rcases c with _ | ⟨_, _⟩
    · dsimp only [F]; split_ifs
      · exact hIoi_pos zero_le_one
      · exact poissonStreamMeasure_eval0_Ioo_pos (by positivity)
          (div_lt_div_of_pos_right (by linarith) hNpos)
    · exact hIoi_pos hγ.le
  let E_init0 : Set (NeuronClockSample ℤ) := (S : Set (NeuronClockIndex ℤ)).pi F
  have hinit_iff {ω : NeuronClockSample ℤ}
      (hlim : ∀ c, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop) :
      neuronBefore γ 1 ω ∈ E_init0 ↔ ω ∈ E_init0 := forall₂_congr fun c hc ↦ by
    rcases c with i | ⟨_, _⟩
    · have hi : i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hc
        rcases hc with ⟨_, _, h⟩ | ⟨_, hj, h⟩ <;> cases h; exact hj
      dsimp only [F]; rw [neuronBefore_inl]; split_ifs with hb
      · exact streamBefore_zero_gt_iff zero_le_one (hlim _)
      · exact streamBefore_zero_mem_Ioo_iff (by positivity) zero_le_one (div_le_one_of_le₀
          (by rw [Finset.mem_Icc] at hi; exact_mod_cast (by omega : i.natAbs + 1 ≤ N)) hNpos.le)
          (hlim _)
    · rw [neuronBefore_inr]; dsimp only [F]
      simpa [mul_one] using streamBefore_zero_gt_iff hγ.le (hlim _)
  have hE_init_pos : 0 < μ (neuronBefore γ 1 ⁻¹' E_init0) := by
    rw [measure_congr (ae_nonexplosive_neuronGraphicalMeasure.mono fun _ hlim ↦ hinit_iff hlim),
        show μ E_init0 = ∏ c ∈ S, poissonStreamMeasure (F c) by
        dsimp only [μ, E_init0]; rw [neuronGraphicalMeasure_def, Measure.infinitePi_pi _ hF_meas]]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun c hc ↦ (hF_pos c hc).ne')
  let E_perc : Set (NeuronClockSample ℤ) :=
    {ω | ∀ M : ℕ, ∃ n ≥ M, HasParityOpenPath (fun x ↦ blockOpen N γ x ω) (0, 0) (0, 2 * n)}
  have hE_perc_meas : MeasurableSet E_perc := by
    rw [show E_perc = ⋂ M : ℕ, ⋃ n : ℕ, ⋃ (_ : M ≤ n),
      {ω | HasParityOpenPath (fun x ↦ blockOpen N γ x ω) (0, 0) (0, 2 * n)} by ext; simp [E_perc]]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_hasParityOpenPath (measurable_blockOpen hN γ) (0, 0) (0, 2 * n)
  have hprod_pos : 0 < μ (neuronBefore γ 1 ⁻¹' E_init0 ∩ neuronRestart γ 1 ⁻¹' E_perc) := by
    rw [(indepFun_neuronBefore_neuronRestart γ 1).measure_inter_preimage_eq_mul E_init0 E_perc
        (MeasurableSet.pi S.countable_toSet hF_meas) hE_perc_meas,
      (measurePreserving_neuronRestart (V := ℤ) γ 1).measure_preimage
        hE_perc_meas.nullMeasurableSet]
    exact ENNReal.mul_pos hE_init_pos.ne' ((ENNReal.toReal_pos_iff.mp
      (parityInfiniteReturn_pos μ (blockOpen N γ) (measurable_blockOpen hN γ)
        (isRowwiseOneDependentParity_blockOpen hN γ) prob_blockOpen_false_le)).1).ne'
  have hae_sub : (neuronBefore γ 1 ⁻¹' E_init0 ∩ neuronRestart γ 1 ⁻¹' E_perc) ≤ᵐ[μ]
      etaLocalSurvivalEvent intGraph γ (unitConfig 0) 0 := by
    have hqmp := (measurePreserving_neuronRestart (V := ℤ) γ 1).quasiMeasurePreserving
    filter_upwards [ae_mem_goodNeuronSample, ae_etaBoxProcess_le_etaProcess γ,
      ae_etaProcess_iterNeuronRestart hγ.le zero_le_one,
      hqmp.ae ae_percolation_implies_localSurvival,
      hqmp.ae (ae_rightContinuous_etaProcess intGraph intGraph_degree_le γ)]
      with ω hgood hbox hm1 hperc1 hrc1 ⟨hinit, hperc_ω⟩
    have hωE := (hinit_iff (mem_goodNeuronSample_iff.mp hgood).2.1).mp hinit
    have hmem_inl (i : ℤ) (h1 : -(N : ℤ) ≤ i) (h2 : i ≤ (N : ℤ)) :
        (.inl i : NeuronClockIndex ℤ) ∈ (S : Set (NeuronClockIndex ℤ)) :=
      Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨h1, h2⟩, rfl⟩))
    have hgoodBox := etaBoxProcess_unitConfig_goodInterval hN hγ hgood
      (fun i hi ↦ hωE (.inr (i, 0)) (Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))))
      (fun i hi ↦ by
        have hi' : i = -(N : ℤ) ∨ i = (N : ℤ) := by simpa using hi
        have h := hωE (.inl i) (hmem_inl i (by rcases hi' with rfl | rfl <;> omega)
          (by rcases hi' with rfl | rfl <;> omega))
        dsimp only [F] at h; rwa [ite_eq_left hi'] at h)
      (fun j hj ↦ by
        have hR := hωE (.inl (j : ℤ)) (hmem_inl (j : ℤ) (by omega) (by omega))
        have hL := hωE (.inl (-(j : ℤ))) (hmem_inl (-(j : ℤ)) (by omega) (by omega))
        dsimp only [F] at hR hL; rw [ite_eq_right (by omega)] at hR hL
        exact ⟨by simpa using hR, by simpa using hL⟩)
    have hsurv1 := mem_etaLocalSurvivalEvent_iff.mp (hperc1 _ (isGoodInterval_mono_config
      (hbox _ (unitConfig 0) 1 (fun _ ↦ by rw [unitConfig_apply]; split_ifs <;> omega)
        (by rw [support_unitConfig, Finset.singleton_subset_iff, Finset.mem_Ioo]; omega))
      hgoodBox) hperc_ω)
    rw [mem_etaLocalSurvivalEvent_iff]; intro t₀
    obtain ⟨t₁, ht₁, hact1⟩ := hsurv1 (max (t₀ - 1) 0)
    have ht1_pos : 0 < t₁ := (le_max_right (t₀ - 1) 0).trans_lt ht₁
    obtain ⟨δ, hδ, hconst⟩ := hrc1 (etaProcess intGraph γ (unitConfig 0) ω 1) t₁ ht1_pos.le
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right t₁ hδ)
    refine ⟨1 + (q : ℝ), by linarith [le_max_left (t₀ - 1) 0], ?_⟩
    have hm1q := hm1 1 q (ht1_pos.le.trans hq1.le) (unitConfig 0)
    simp only [Nat.cast_one, one_mul, iterNeuronRestart, Function.iterate_one] at hm1q
    rw [hm1q, hconst (q : ℝ) ⟨hq1.le, hq2.le⟩]; exact hact1
  rw [probEtaLocalSurvival_def, measureReal_def]
  exact ENNReal.toReal_pos (hprod_pos.trans_le (measure_mono_ae hae_sub)).ne' (measure_ne_top _ _)

/-! ### Part 5: Positivity of `γ₁` and `γ_l` on Regular Trees (Proposition 4) -/

private lemma regularTreeGraph_degree_le (d : ℕ) (v : RegularTreeVertex d) :
    (regularTreeGraph d).degree v ≤ d := by
  have h := degree_le_lambdaSup (G := regularTreeGraph d) (w := unitWeight (regularTreeGraph d)) v
  rwa [lambdaSup_unitWeight_regularTree d] at h

private lemma bddAbove_localSurvival_regularTree {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] :
    BddAbove {γ : ℝ | 0 ≤ γ ∧ 0 < probLocalSurvival (regularTreeGraph d) w γ
      (regularTreeRoot d)} := ⟨(lambdaSup (regularTreeGraph d) w : ℝ) - 1, fun γ hγ ↦ by
  by_contra hgt; push Not at hgt
  have h0 := (proposition2_regularTree hd w).2.1 (γ := γ) hgt.le
  have hle := probLocalSurvival_le_probGlobalSurvival (regularTreeGraph d) w
    (regularTreeGraph_degree_le d) γ (regularTreeRoot d)
  linarith [hγ.2]⟩

private lemma exists_gamma_pos_probEtaLocalSurvival_regularTree_pos {d : ℕ} (hd : 2 ≤ d) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ 0 < probEtaLocalSurvival (regularTreeGraph d) γ₀ (regularTreeRoot d) := by
  obtain ⟨γ₀, hγ₀, hsurvZ⟩ := exists_gamma_pos_probEtaLocalSurvival_intGraph_pos
  have hle := probEtaLocalSurvival_le_of_embedding (intToRegularTreeEmb hd)
    (regularTreeGraph_degree_le d) γ₀ 0
  rw [intToRegularTreeEmb_zero hd] at hle; exact ⟨γ₀, hγ₀, hsurvZ.trans_le hle⟩

/-- On every regular tree $\mathbb{T}_d$ with $d \ge 2$, the local-survival critical leakage
parameter of the auxiliary binary process is strictly positive: $\gamma_1 > 0$. -/
theorem gammaEtaLocal_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < gammaEtaLocal (regularTreeGraph d) (regularTreeRoot d) := by
  obtain ⟨γ₀, hγ₀, hsurvT⟩ := exists_gamma_pos_probEtaLocalSurvival_regularTree_pos hd
  have hbdd : BddAbove {γ : ℝ | 0 ≤ γ ∧
      0 < probEtaLocalSurvival (regularTreeGraph d) γ (regularTreeRoot d)} :=
    (bddAbove_localSurvival_regularTree hd (unitWeight (regularTreeGraph d))).mono fun γ hγ ↦ by
      exact ⟨hγ.1, hγ.2.trans_le (probEtaLocalSurvival_le_probLocalSurvival _ _ γ _)⟩
  rw [gammaEtaLocal_def]; exact hγ₀.trans_le (le_csSup hbdd ⟨hγ₀.le, hsurvT⟩)

/-- On every regular tree $\mathbb{T}_d$ with $d \ge 2$ and every valid weight matrix $w$, the
local-survival critical leakage parameter is strictly positive: $\gamma_l > 0$. -/
theorem proposition4_gammaLocal_pos {d : ℕ} (hd : 2 ≤ d)
    (w : RegularTreeVertex d → RegularTreeVertex d → ℕ)
    [IsValidWeightMatrix (regularTreeGraph d) w] :
    0 < gammaLocal (regularTreeGraph d) w (regularTreeRoot d) := by
  obtain ⟨γ₀, hγ₀, hsurvT⟩ := exists_gamma_pos_probEtaLocalSurvival_regularTree_pos hd
  rw [gammaLocal_def]
  exact (gammaEtaLocal_pos hd).trans_le (by
    rw [gammaEtaLocal_def]
    exact csSup_le_csSup (bddAbove_localSurvival_regularTree hd w) ⟨γ₀, hγ₀.le, hsurvT⟩
      fun γ hγ ↦ ⟨hγ.1, hγ.2.trans_le (probEtaLocalSurvival_le_probLocalSurvival _ w γ _)⟩)

end Papers.arxiv_2102_03416
