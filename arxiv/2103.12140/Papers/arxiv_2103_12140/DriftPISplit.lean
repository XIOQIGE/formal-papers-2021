module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rami Atar, Isaac Keslassy, Gal Mendelson,
   Ariel Orda, Shay Vargaftik, "On the Persistent-Idle Load Distribution Policy Under Batch
   Arrivals and Random Service Capacity", arXiv:2103.12140v1, https://arxiv.org/abs/2103.12140v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12140.MomentsPISplit
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sampled-Chain Lyapunov Drift for PI-Split

Formalization of the $\mathcal{F}^{\xi}_{\tau_k^S}$ negative Lyapunov drift lemma
(`piSplit_lem_drift`) for PI-Split under $\lambda < \sum_{i=1}^n \mu_i$ ($n \ge 2$). When
$|I(\alpha)| \le 1$, single-excursion estimates transfer directly from PI via
`integral_stoppedExcursion_piSplitPathLaw_eq_pi`; when $|I(\alpha)| \ge 2$, the proof handles
both $\tau_0^S = 1$ and $\tau_0^S > 1$ via `integral_stoppedExcursion_piSplitPathLaw`,
`piSplitExcDelta_bounds_of_two_le`, and the Lyapunov radius bound from `exists_piDriftParams`.

## Main declarations

* `piSplitPathLaw_single_excursion_set_drift`: Single-excursion negative drift conditioned on
  $LI(1) = l_0$ outside `piSplitFiniteSet`.
* `piSplit_drift_at_params`: Explicit-parameter $\mathcal{F}^\xi_{\tau_k^S}$ sampled-chain
  negative drift for PI-Split.
* `piSplit_lem_drift`: Existential $\mathcal{F}^\xi_{\tau_k^S}$ sampled-chain Lyapunov drift
  lemma for PI-Split under $\lambda < \sum_{i=1}^n \mu_i$ and $n \ge 2$.

## Source correspondence

* `main.tex` (`arXiv:2103.12140v1`), Section 3.4, proof of Theorem 3.4.

## Formalization notes

* `main.tex:1071` assumes $\tau_0^S = 1$ whenever $|I(\alpha)| \ge 2$, and `main.tex:1079–1089`
  bounds the idle servers' contribution assuming one slot; we handle arbitrary excursions
  $1 \le \tau_0^S \le 1 + a(1)$ via `SplitExcOmega`, yielding the random-sum bound
  $2(1 + \mathbb{E}[a^2])\mathbb{E}[a^2] + n\mathbb{E}[a^2] + \varepsilon(1 + \lambda)$
  matched by the threshold in `exists_piDriftParams`.
-/

public section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2103_12140

/-! ### Single-excursion negative drift for PI-Split -/

private lemma integral_comp_measurePreserving_split {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) (g : β → ℝ) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable (hf.map_eq ▸ hg)]

private noncomputable def segLenSplit {n : ℕ}
    (seg : Σ T : ℕ, Fin (T + 1) → FullState n) : ℕ :=
  seg.1

private noncomputable def segLastSplit {n : ℕ}
    (seg : Σ T : ℕ, Fin (T + 1) → FullState n) : FullState n :=
  seg.2 ⟨seg.1, Nat.lt_succ_self seg.1⟩

private noncomputable def segFirstLISplit {n : ℕ}
    (seg : Σ T : ℕ, Fin (T + 1) → FullState n) : Fin n :=
  if h : 1 < seg.1 + 1 then (seg.2 ⟨1, h⟩).2 else (seg.2 ⟨0, Nat.zero_lt_succ seg.1⟩).2

private lemma nat_rpow_le_sq {k : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (k : ℝ) ^ (1 + γ) ≤ (k : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Real.zero_rpow (ne_of_gt (by linarith : (0 : ℝ) < 1 + γ))]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simpa only [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_le hk1 (by linarith : 1 + γ ≤ (2 : ℝ))

private lemma integrable_a_of_a_sq (νA : Measure ℕ) [IsProbabilityMeasure νA]
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) νA) :
    Integrable (fun a : ℕ ↦ (a : ℝ)) νA := by
  refine ((integrable_const (1 : ℝ)).add hA_int).mono'
    (measurable_of_countable _).aestronglyMeasurable ?_
  filter_upwards with a
  rw [Real.norm_of_nonneg (Nat.cast_nonneg a)]
  have hnon : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  dsimp only [Pi.add_apply]
  nlinarith

private lemma setIntegral_splitExc_indep_l0 {n : ℕ} (νA : Measure ℕ) (νB : Measure ℝ)
    (νS : Fin n → Measure ℕ) [IsProbabilityMeasure νA] [IsProbabilityMeasure νB]
    [∀ i, IsProbabilityMeasure (νS i)] (α : FullState n) (l₀ : Fin n)
    (G : ((ℕ × (Fin n → ℕ)) × ℝ) × ExcOmega n → ℝ)
    (hG_int : Integrable (fun p : SplitExcOmega n ↦ G (p.1.2, p.2))
      (splitExcLaw νA νB νS α)) :
    ∫ p in {p : SplitExcOmega n | p.1.1 = l₀}, G (p.1.2, p.2) ∂(splitExcLaw νA νB νS α) =
      ((liKernel α) {l₀}).toReal *
        ∫ z : (ℕ × (Fin n → ℕ)) × ℝ, (∫ w : ExcOmega n, G (z, w) ∂(excLaw νA νS))
          ∂((slotNoiseMeasure νA νS).prod νB) := by
  let P₀ : Measure ((ℕ × (Fin n → ℕ)) × ℝ) := (slotNoiseMeasure νA νS).prod νB
  let P₁ : Measure (Fin n × ((ℕ × (Fin n → ℕ)) × ℝ)) := (liKernel α).prod P₀
  let P₂ : Measure (ExcOmega n) := excLaw νA νS
  have hS_meas : MeasurableSet {p : SplitExcOmega n | p.1.1 = l₀} :=
    (measurable_fst.comp measurable_fst) (measurableSet_singleton l₀)
  let h : SplitExcOmega n → ℝ := fun p ↦ if p.1.1 = l₀ then G (p.1.2, p.2) else 0
  have hh_eq : {p : SplitExcOmega n | p.1.1 = l₀}.indicator (fun p ↦ G (p.1.2, p.2)) = h := by
    ext p
    by_cases hp : p.1.1 = l₀ <;> simp [h, Set.indicator, hp]
  have hh_int : Integrable h (P₁.prod P₂) := by
    have h1 := hG_int.indicator hS_meas
    rw [hh_eq, splitExcLaw_def] at h1
    exact h1
  rw [← integral_indicator hS_meas, hh_eq, splitExcLaw_def]
  change ∫ p, h p ∂(P₁.prod P₂) = _
  rw [integral_prod h hh_int]
  have houter_int : Integrable (fun q : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ) ↦
      ∫ w : ExcOmega n, h (q, w) ∂P₂) P₁ :=
    hh_int.integral_prod_left
  have houter_eq : ∀ q : Fin n × ((ℕ × (Fin n → ℕ)) × ℝ),
      ∫ w : ExcOmega n, h (q, w) ∂P₂ =
        if q.1 = l₀ then ∫ w : ExcOmega n, G (q.2, w) ∂P₂ else 0 := fun q ↦ by
    dsimp only [h]
    split_ifs with hq
    · rfl
    · simp
  simp_rw [houter_eq] at houter_int ⊢
  rw [integral_prod (fun q ↦ if q.1 = l₀ then ∫ w : ExcOmega n, G (q.2, w) ∂P₂ else 0) houter_int]
  have hinner_eq : ∀ l' : Fin n,
      ∫ z : (ℕ × (Fin n → ℕ)) × ℝ,
          (if l' = l₀ then ∫ w : ExcOmega n, G (z, w) ∂P₂ else 0) ∂P₀ =
        if l' = l₀ then ∫ z : (ℕ × (Fin n → ℕ)) × ℝ,
          (∫ w : ExcOmega n, G (z, w) ∂P₂) ∂P₀ else 0 := fun l' ↦ by
    split_ifs <;> simp
  simp_rw [hinner_eq]
  have hind : (fun l' : Fin n ↦ if l' = l₀ then ∫ z : (ℕ × (Fin n → ℕ)) × ℝ,
      (∫ w : ExcOmega n, G (z, w) ∂P₂) ∂P₀ else 0) =
      ({l₀} : Set (Fin n)).indicator fun _ ↦
        ∫ z : (ℕ × (Fin n → ℕ)) × ℝ, (∫ w : ExcOmega n, G (z, w) ∂P₂) ∂P₀ := by
    ext l'
    simp [Set.indicator]
  rw [hind, integral_indicator (measurableSet_singleton l₀), setIntegral_const, smul_eq_mul,
    Measure.real_def]

/-- Single-excursion negative drift for the PI-Split chain starting from
$\beta \in \Omega \setminus B(\mathcal{C})$ conditioned on $LI(1) = l_0$. -/
theorem piSplitPathLaw_single_excursion_set_drift {n smax : ℕ} (hn : 2 ≤ n) (hsmax : 1 ≤ smax)
    (νA : Measure ℕ) (νB : Measure ℝ) (νS : Fin n → Measure ℕ)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f)
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) νA)
    {γ ε u C_rrw C_set : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hu_gt : (smax : ℝ) ^ 2 < u) (hC_rrw_nn : 0 ≤ C_rrw)
    (hC_rrw : ∀ i : Fin n,
      (16 * (sigmaASq νA + sigmaSSq νS i) +
        8 * Real.sqrt (sigmaASq νA + sigmaSSq νS i) * max 0 (lam νA - mu νS i)) ^
          ((1 + γ) / 2) ≤ C_rrw)
    (hγ_neg : ∀ j : Fin n,
      (max 0 (lam νA - mu νS j)) ^ (1 + γ) - ∑ i ∈ Finset.univ.erase j, mu νS i ≤ -2 * ε)
    (hu_neg : ∀ x : ℝ, u / (smax : ℝ) < x →
      ε * x - 2 * ε * x ^ (1 + γ) + C_rrw * x ^ ((3 : ℝ) / 4 * (1 + γ)) +
        ((n : ℝ) - 1) * (smax : ℝ) * x ^ γ < 0)
    (hC_set_pi : (n : ℝ) * ((smax : ℝ) * u +
      (ε * u +
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
          (fun i : Fin n ↦ (max 0 (lam νA - mu νS i)) ^ (1 + γ))) * u ^ (1 + γ) +
        C_rrw * u ^ ((3 : ℝ) / 4 * (1 + γ))) ^ (1 / γ)) < C_set)
    (hC_set_split : (n : ℝ) * ((n : ℝ) * (∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) +
      2 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) * (∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) +
      ε * (1 + lam νA) + 1) ^ (1 / γ) < C_set)
    {β : FullState n} (hβ_chg : β ∈ changeSet n) (hβ_out : β ∉ lyapunovBall C_set)
    (l₀ : Fin n) :
    ∫ η in {η : ℕ → FullState n | (η 1).2 = l₀},
        (lyapunovFun γ (sampledChain n 0 η) - lyapunovFun γ β)
        ∂(piSplitPathLaw νA νB νS f hf β) ≤
      -ε * ∫ η in {η : ℕ → FullState n | (η 1).2 = l₀},
        ((WithTop.untopD 0 (tau0 n η) : ℕ) : ℝ)
        ∂(piSplitPathLaw νA νB νS f hf β) := by
  have hL1_meas : MeasurableSet {η : ℕ → FullState n | (η 1).2 = l₀} :=
    (measurable_snd.comp (measurable_pi_apply 1)) (measurableSet_singleton l₀)
  let φ : (Σ T : ℕ, Fin (T + 1) → FullState n) → ℝ := fun seg ↦
    if segFirstLISplit seg = l₀ then lyapunovFun γ (segLastSplit seg) - lyapunovFun γ β else 0
  let ψ : (Σ T : ℕ, Fin (T + 1) → FullState n) → ℝ := fun seg ↦
    if segFirstLISplit seg = l₀ then (segLenSplit seg : ℝ) else 0
  have hae_split := ae_isValidPISplitPath_piSplitPathLaw νA νB νS hf hS_supp β
  have hleft_split :
      {η : ℕ → FullState n | (η 1).2 = l₀}.indicator
          (fun η ↦ lyapunovFun γ (sampledChain n 0 η) - lyapunovFun γ β) =ᵐ[
            piSplitPathLaw νA νB νS f hf β]
        fun η ↦ φ ⟨WithTop.untopD 0 (tau0 n η), fun j ↦ η j.1⟩ := by
    filter_upwards [hae_split] with η hη
    have h1 := one_le_untopD_tau0_of_isValidPISplitPath hn hf hη
    have hfirst : segFirstLISplit ⟨WithTop.untopD 0 (tau0 n η), fun j ↦ η j.1⟩ = (η 1).2 := by
      dsimp only [segFirstLISplit]
      rw [dite_eq_left (by omega)]
    have hlast : segLastSplit ⟨WithTop.untopD 0 (tau0 n η), fun j ↦ η j.1⟩ =
        sampledChain n 0 η := by
      simp [segLastSplit, sampledChain_def]
    dsimp only [φ, Set.indicator]
    rw [hfirst, hlast]
    by_cases h : (η 1).2 = l₀ <;> simp [h]
  have hright_split :
      {η : ℕ → FullState n | (η 1).2 = l₀}.indicator
          (fun η ↦ ((WithTop.untopD 0 (tau0 n η) : ℕ) : ℝ)) =ᵐ[
            piSplitPathLaw νA νB νS f hf β]
        fun η ↦ ψ ⟨WithTop.untopD 0 (tau0 n η), fun j ↦ η j.1⟩ := by
    filter_upwards [hae_split] with η hη
    have h1 := one_le_untopD_tau0_of_isValidPISplitPath hn hf hη
    have hfirst : segFirstLISplit ⟨WithTop.untopD 0 (tau0 n η), fun j ↦ η j.1⟩ = (η 1).2 := by
      dsimp only [segFirstLISplit]
      rw [dite_eq_left (by omega)]
    dsimp only [ψ, segLenSplit, Set.indicator]
    rw [hfirst]
    by_cases h : (η 1).2 = l₀ <;> simp [h]
  rw [← integral_indicator hL1_meas, integral_congr_ae hleft_split,
    ← integral_indicator hL1_meas, integral_congr_ae hright_split]
  by_cases hcard : (idleServers β.1).card ≤ 1
  · have hpi_sq := (piPathLaw_tau0_second_moment_le hn νA νS hS_supp hA_int β).1
    have hpi_τ := (piPathLaw_tau0_integrable hn νA νS hS_supp β).1
    have hφ_pi : Integrable (fun η : ℕ → FullState n ↦
        φ ⟨WithTop.untopD 0 (tau0 n η), fun j ↦ η j.1⟩) (piPathLaw νA νS β) := by
      refine ((hpi_sq.const_mul (n : ℝ)).add (integrable_const (lyapunovFun γ β))).mono'
        (((measurable_of_seg_split φ).comp (measurable_f1_seg_split n)).aestronglyMeasurable) ?_
      filter_upwards with η
      dsimp only [φ, segLastSplit]
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [abs_le]
        have h0 : 0 ≤ lyapunovFun γ (η (WithTop.untopD 0 (tau0 n η))) := lyapunovFun_nonneg γ _
        have h1 : lyapunovFun γ (η (WithTop.untopD 0 (tau0 n η))) ≤
            (n : ℝ) * (max (maxQueue (η (WithTop.untopD 0 (tau0 n η))).1) 1 : ℝ) ^ 2 :=
          lyapunovFun_le_mul_sq hγ0 hγ1 _
        have hβ0 : 0 ≤ lyapunovFun γ β := lyapunovFun_nonneg γ β
        simp only [Pi.add_apply, sampledChain_def, tauSeq_zero] at h1 ⊢
        constructor <;> linarith
      · rw [abs_zero]
        have h0 : 0 ≤ (n : ℝ) * (max (maxQueue (sampledChain n 0 η).1) 1 : ℝ) ^ 2 := by positivity
        have hβ0 : 0 ≤ lyapunovFun γ β := lyapunovFun_nonneg γ β
        simp only [Pi.add_apply]
        linarith
    have hψ_pi : Integrable (fun η : ℕ → FullState n ↦
        ψ ⟨WithTop.untopD 0 (tau0 n η), fun j ↦ η j.1⟩) (piPathLaw νA νS β) := by
      refine hpi_τ.mono'
        (((measurable_of_seg_split ψ).comp (measurable_f1_seg_split n)).aestronglyMeasurable) ?_
      filter_upwards with η
      dsimp only [ψ, segLenSplit]
      split_ifs <;> simp [Nat.cast_nonneg]
    have hae_pi := ae_isValidPIPath_piPathLaw νA νS hS_supp β
    have hleft_pi :
        {η : ℕ → FullState n | (η 1).2 = l₀}.indicator
            (fun η ↦ lyapunovFun γ (sampledChain n 0 η) - lyapunovFun γ β) =ᵐ[
              piPathLaw νA νS β]
          fun η ↦ φ ⟨WithTop.untopD 0 (tau0 n η), fun j ↦ η j.1⟩ := by
      filter_upwards [hae_pi] with η hη
      have h1 := one_le_untopD_tau0_of_isValidPIPath hn hη
      have hfirst : segFirstLISplit ⟨WithTop.untopD 0 (tau0 n η), fun j ↦ η j.1⟩ = (η 1).2 := by
        dsimp only [segFirstLISplit]
        rw [dite_eq_left (by omega)]
      have hlast : segLastSplit ⟨WithTop.untopD 0 (tau0 n η), fun j ↦ η j.1⟩ =
          sampledChain n 0 η := by
        simp [segLastSplit, sampledChain_def]
      dsimp only [φ, Set.indicator]
      rw [hfirst, hlast]
      by_cases h : (η 1).2 = l₀ <;> simp [h]
    have hright_pi :
        {η : ℕ → FullState n | (η 1).2 = l₀}.indicator
            (fun η ↦ ((WithTop.untopD 0 (tau0 n η) : ℕ) : ℝ)) =ᵐ[piPathLaw νA νS β]
          fun η ↦ ψ ⟨WithTop.untopD 0 (tau0 n η), fun j ↦ η j.1⟩ := by
      filter_upwards [hae_pi] with η hη
      have h1 := one_le_untopD_tau0_of_isValidPIPath hn hη
      have hfirst : segFirstLISplit ⟨WithTop.untopD 0 (tau0 n η), fun j ↦ η j.1⟩ = (η 1).2 := by
        dsimp only [segFirstLISplit]
        rw [dite_eq_left (by omega)]
      dsimp only [ψ, segLenSplit, Set.indicator]
      rw [hfirst]
      by_cases h : (η 1).2 = l₀ <;> simp [h]
    rw [(integral_stoppedExcursion_piSplitPathLaw_eq_pi hn νA νB νS hf hS_supp hcard φ hφ_pi).2,
      (integral_stoppedExcursion_piSplitPathLaw_eq_pi hn νA νB νS hf hS_supp hcard ψ hψ_pi).2,
      ← integral_congr_ae hleft_pi, ← integral_congr_ae hright_pi,
      integral_indicator hL1_meas, integral_indicator hL1_meas]
    exact piPathLaw_single_excursion_set_drift hn hsmax νA νS hS_supp hA_int hγ0 hγ1 hε hu_gt
      hC_rrw_nn hC_rrw hγ_neg hu_neg hC_set_pi hβ_chg hβ_out l₀
  · have hcard2 : 2 ≤ (idleServers β.1).card := by omega
    have hA1 := integrable_a_of_a_sq νA hA_int
    obtain ⟨hB_int, _⟩ := splitExc_arrivalMajorant_integrable_and_integral νA νB νS hA_int β
    obtain ⟨ha2_int, _⟩ := splitExc_arr0_sq_integrable_and_integral νA νB νS hA_int β
    have ha1_int : Integrable (fun p : SplitExcOmega n ↦ (p.1.2.1.1 : ℝ))
        (splitExcLaw νA νB νS β) :=
      (measurePreserving_splitExc_arr0 νA νB νS β).integrable_comp_of_integrable hA1
    have hφ2_int : Integrable (fun p : SplitExcOmega n ↦
        φ ⟨piSplitExcDelta f β p, fun j ↦ piSplitExcState f β j.1 p⟩)
          (splitExcLaw νA νB νS β) := by
      let B_fn : SplitExcOmega n → ℝ := fun p ↦
        2 * (p.1.2.1.1 : ℝ) ^ 2 +
          2 * (p.1.2.1.1 : ℝ) * ∑ r ∈ Finset.range p.1.2.1.1, ((p.2 r).1 : ℝ) ^ 2
      let dom : SplitExcOmega n → ℝ := fun p ↦
        (n : ℝ) * (2 * (max (maxQueue β.1) 1 : ℝ) ^ 2 + 2 * B_fn p) + lyapunovFun γ β
      have hdom_int : Integrable dom (splitExcLaw νA νB νS β) :=
        (((integrable_const _).add (hB_int.const_mul 2)).const_mul _).add (integrable_const _)
      have hmeas : Measurable (fun p : SplitExcOmega n ↦
          φ ⟨piSplitExcDelta f β p, fun j ↦ piSplitExcState f β j.1 p⟩) :=
        (measurable_of_seg_split φ).comp (measurable_f2_seg_split hf β)
      refine hdom_int.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_service_pos_splitExcLaw νA νB νS hS_supp β] with p ⟨hp_li, hp_s0, hp_w⟩
      have hsq := splitExc_ae_maxQueue_sq_le hf hcard2 hp_li hp_s0 hp_w
      have hL1 := lyapunovFun_le_mul_sq hγ0 hγ1 (piSplitExcState f β (piSplitExcDelta f β p) p)
      have hL0 : 0 ≤ lyapunovFun γ (piSplitExcState f β (piSplitExcDelta f β p) p) :=
        lyapunovFun_nonneg γ _
      have hβ0 : 0 ≤ lyapunovFun γ β := lyapunovFun_nonneg γ β
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hmul : (n : ℝ) * (max (maxQueue (piSplitExcState f β (piSplitExcDelta f β p) p).1) 1 :
          ℝ) ^ 2 ≤ (n : ℝ) * (2 * (max (maxQueue β.1) 1 : ℝ) ^ 2 + 2 * B_fn p) :=
        mul_le_mul_of_nonneg_left hsq hn_nn
      dsimp only [φ, segLastSplit, dom]
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [abs_le]
        constructor <;> linarith
      · rw [abs_zero]
        linarith
    have hψ2_int : Integrable (fun p : SplitExcOmega n ↦
        ψ ⟨piSplitExcDelta f β p, fun j ↦ piSplitExcState f β j.1 p⟩)
          (splitExcLaw νA νB νS β) := by
      have hmeas : Measurable (fun p : SplitExcOmega n ↦
          ψ ⟨piSplitExcDelta f β p, fun j ↦ piSplitExcState f β j.1 p⟩) :=
        (measurable_of_seg_split ψ).comp (measurable_f2_seg_split hf β)
      refine ((integrable_const (1 : ℝ)).add ha1_int).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_service_pos_splitExcLaw νA νB νS hS_supp β] with p ⟨hp_li, _, hp_w⟩
      have hb := piSplitExcDelta_bounds_of_two_le hf hcard2 hp_li hp_w
      have hcast : (piSplitExcDelta f β p : ℝ) ≤ 1 + (p.1.2.1.1 : ℝ) := by
        exact_mod_cast hb.2
      dsimp only [ψ, segLenSplit, Pi.add_apply]
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact hcast
      · rw [abs_zero]
        have : (0 : ℝ) ≤ (p.1.2.1.1 : ℝ) := Nat.cast_nonneg _
        linarith
    obtain ⟨_, hleft_split_2⟩ :=
      integral_stoppedExcursion_piSplitPathLaw hn νA νB νS hf hS_supp β φ hφ2_int
    obtain ⟨_, hright_split_2⟩ :=
      integral_stoppedExcursion_piSplitPathLaw hn νA νB νS hf hS_supp β ψ hψ2_int
    rw [hleft_split_2, hright_split_2]
    have hcomb_int : Integrable (fun p : SplitExcOmega n ↦
        φ ⟨piSplitExcDelta f β p, fun j ↦ piSplitExcState f β j.1 p⟩ +
          ε * ψ ⟨piSplitExcDelta f β p, fun j ↦ piSplitExcState f β j.1 p⟩)
          (splitExcLaw νA νB νS β) :=
      hφ2_int.add (hψ2_int.const_mul ε)
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    obtain ⟨j_max, _, hj_max_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty β.1
    have hqmax_eq : β.1 j_max = maxQueue β.1 := by
      rw [maxQueue_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
      exact hj_max_eq.symm
    have hβ_sum : C_set < ∑ i : Fin n, (β.1 i : ℝ) := by simpa [mem_lyapunovBall_iff] using hβ_out
    have hsum_le : ∑ i : Fin n, (β.1 i : ℝ) ≤ (n : ℝ) * (β.1 j_max : ℝ) := by
      calc ∑ i : Fin n, (β.1 i : ℝ) ≤ ∑ _ : Fin n, (β.1 j_max : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Nat.cast_le.mpr (hqmax_eq ▸ le_maxQueue β.1 i)
        _ = (n : ℝ) * (β.1 j_max : ℝ) := by simp
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    let EA2 : ℝ := ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA
    have hEA2_nn : 0 ≤ EA2 := integral_nonneg fun a ↦ sq_nonneg (a : ℝ)
    let K_split : ℝ := (n : ℝ) * EA2 + 2 * (1 + EA2) * EA2 + ε * (1 + lam νA) + 1
    have hK_ge1 : 1 ≤ K_split := by
      have hlam_nn : 0 ≤ lam νA := lam_nonneg νA
      have hnEA : 0 ≤ (n : ℝ) * EA2 := by positivity
      have h2EA : 0 ≤ 2 * (1 + EA2) * EA2 := by positivity
      have heps : 0 ≤ ε * (1 + lam νA) := by positivity
      dsimp only [K_split]
      linarith
    have hK_pos : 0 < K_split := by linarith
    have hK_pow_lt : K_split ^ (1 / γ) < (β.1 j_max : ℝ) :=
      lt_of_mul_lt_mul_left (hC_set_split.trans (hβ_sum.trans_le hsum_le)) hn_pos.le
    have hK_lt_pow : K_split < (β.1 j_max : ℝ) ^ γ := by
      have h1 : (K_split ^ (1 / γ)) ^ γ = K_split := by
        rw [← Real.rpow_mul hK_pos.le, one_div_mul_cancel (ne_of_gt hγ0), Real.rpow_one]
      calc K_split = (K_split ^ (1 / γ)) ^ γ := h1.symm
        _ < (β.1 j_max : ℝ) ^ γ := Real.rpow_lt_rpow (Real.rpow_nonneg hK_pos.le _) hK_pow_lt hγ0
    have hj_max_pos : 0 < β.1 j_max := by
      have h1_lt : (1 : ℝ) < (β.1 j_max : ℝ) :=
        lt_of_le_of_lt (Real.one_le_rpow hK_ge1 (by positivity)) hK_pow_lt
      exact Nat.cast_pos.mp (zero_lt_one.trans h1_lt)
    have hj_max_not_idle : j_max ∉ idleServers β.1 := by
      rw [mem_idleServers]
      omega
    let G : ((ℕ × (Fin n → ℕ)) × ℝ) × ExcOmega n → ℝ := fun ⟨z, w⟩ ↦
      (n : ℝ) * (z.1.1 : ℝ) ^ 2 +
        (2 * (z.1.1 : ℝ) ^ 2 + 2 * (z.1.1 : ℝ) * ∑ r ∈ Finset.range z.1.1, ((w r).1 : ℝ) ^ 2) +
        ε * (1 + (z.1.1 : ℝ)) - (β.1 j_max : ℝ) ^ γ
    have hG_int : Integrable (fun p : SplitExcOmega n ↦ G (p.1.2, p.2))
        (splitExcLaw νA νB νS β) :=
      (((ha2_int.const_mul (n : ℝ)).add hB_int).add
        (((integrable_const (1 : ℝ)).add ha1_int).const_mul ε)).sub (integrable_const _)
    have hae_bound :
        (fun p : SplitExcOmega n ↦
          φ ⟨piSplitExcDelta f β p, fun j ↦ piSplitExcState f β j.1 p⟩ +
            ε * ψ ⟨piSplitExcDelta f β p, fun j ↦ piSplitExcState f β j.1 p⟩) ≤ᵐ[
              splitExcLaw νA νB νS β]
          fun p ↦ if p.1.1 = l₀ then G (p.1.2, p.2) else 0 := by
      filter_upwards [ae_service_pos_splitExcLaw νA νB νS hS_supp β] with p ⟨hp_li, hp_s0, hp_w⟩
      have hD := piSplitExcDelta_bounds_of_two_le hf hcard2 hp_li hp_w
      have hfirst : segFirstLISplit ⟨piSplitExcDelta f β p, fun j ↦ piSplitExcState f β j.1 p⟩ =
          p.1.1 := by
        dsimp only [segFirstLISplit]
        rw [dite_eq_left (by omega)]
        exact snd_piSplitExcState_of_pos f β le_rfl p
      dsimp only [φ, ψ, segLastSplit, segLenSplit]
      rw [hfirst]
      split_ifs with hp_l₀
      · obtain ⟨hnot, hidle, hself⟩ :=
          fst_piSplitExcState_le_of_two_le hf hcard2 hp_li hp_s0 hp_w
        set Y := piSplitExcState f β (piSplitExcDelta f β p) p
        set a₀ := p.1.2.1.1
        have hj_max_le : Y.1 j_max ≤ β.1 j_max - 1 := hnot j_max hj_max_not_idle
        have hj_max_diff : (Y.1 j_max : ℝ) ^ (1 + γ) - (β.1 j_max : ℝ) ^ (1 + γ) ≤
            -((β.1 j_max : ℝ) ^ γ) := by
          have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _)
            (Nat.cast_le (α := ℝ).mpr hj_max_le) (by linarith : (0 : ℝ) ≤ 1 + γ)
          have hsub := sub_nat_rpow_le (β.1 j_max) 1 hγ0 hγ1
          have hmin : min (β.1 j_max : ℝ) (1 : ℝ) = 1 :=
            min_eq_right (by exact_mod_cast hj_max_pos)
          rw [Nat.cast_one, hmin, mul_one] at hsub
          exact (sub_le_sub_right hpow _).trans hsub
        have hl'_ne_j : p.1.1 ≠ j_max := by
          intro heq
          have hidle_ne : (idleServers β.1).Nonempty := Finset.card_pos.mp (by omega)
          have hl'_mem : p.1.1 ∈ idleServers β.1 := by
            simpa [isValidInitialLI_iff, Finset.nonempty_iff_ne_empty.mp hidle_ne] using hp_li
          exact hj_max_not_idle (heq ▸ hl'_mem)
        have hself_pow : (Y.1 p.1.1 : ℝ) ^ (1 + γ) ≤
            2 * (a₀ : ℝ) ^ 2 + 2 * (a₀ : ℝ) * ∑ r ∈ Finset.range a₀, ((p.2 r).1 : ℝ) ^ 2 := by
          have h1 : (Y.1 p.1.1 : ℝ) ^ (1 + γ) ≤
              ((a₀ + ∑ r ∈ Finset.range a₀, (p.2 r).1 : ℕ) : ℝ) ^ (1 + γ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hself) (by linarith)
          have h2 : ((a₀ + ∑ r ∈ Finset.range a₀, (p.2 r).1 : ℕ) : ℝ) ^ (1 + γ) ≤
              ((a₀ + ∑ r ∈ Finset.range a₀, (p.2 r).1 : ℕ) : ℝ) ^ 2 :=
            nat_rpow_le_sq hγ0 hγ1
          have h3 : ((a₀ + ∑ r ∈ Finset.range a₀, (p.2 r).1 : ℕ) : ℝ) ^ 2 =
              ((a₀ : ℝ) + ∑ r ∈ Finset.range a₀, ((p.2 r).1 : ℝ)) ^ 2 := by
            push_cast; rfl
          have hadd := add_sq_le (a := (a₀ : ℝ))
            (b := ∑ r ∈ Finset.range a₀, ((p.2 r).1 : ℝ))
          have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range a₀)
            (f := fun r ↦ ((p.2 r).1 : ℝ))
          rw [Finset.card_range] at hcs
          linarith
        have hself_zero : β.1 p.1.1 = 0 := by
          have hidle_ne : (idleServers β.1).Nonempty := Finset.card_pos.mp (by omega)
          have hl'_mem : p.1.1 ∈ idleServers β.1 := by
            simpa [isValidInitialLI_iff, Finset.nonempty_iff_ne_empty.mp hidle_ne] using hp_li
          exact (mem_idleServers β.1 p.1.1).mp hl'_mem
        have hrem_le : ∀ i ∈ (Finset.univ.erase p.1.1).erase j_max,
            (Y.1 i : ℝ) ^ (1 + γ) - (β.1 i : ℝ) ^ (1 + γ) ≤ (a₀ : ℝ) ^ 2 := fun i hi ↦ by
          have hine_l : i ≠ p.1.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          by_cases hmem : i ∈ idleServers β.1
          · have hi0 : β.1 i = 0 := (mem_idleServers β.1 i).mp hmem
            rw [hi0, Nat.cast_zero, Real.zero_rpow (ne_of_gt (by linarith)), sub_zero]
            have h1 : (Y.1 i : ℝ) ^ (1 + γ) ≤ (a₀ : ℝ) ^ (1 + γ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (hidle i hmem hine_l))
                (by linarith)
            exact h1.trans (nat_rpow_le_sq hγ0 hγ1)
          · have h1 := hnot i hmem
            have h2 : (Y.1 i : ℝ) ^ (1 + γ) ≤ (β.1 i : ℝ) ^ (1 + γ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) (by linarith)
            have h3 : (0 : ℝ) ≤ (a₀ : ℝ) ^ 2 := sq_nonneg _
            linarith
        have hrem_sum : ∑ i ∈ (Finset.univ.erase p.1.1).erase j_max,
            ((Y.1 i : ℝ) ^ (1 + γ) - (β.1 i : ℝ) ^ (1 + γ)) ≤ (n : ℝ) * (a₀ : ℝ) ^ 2 := by
          calc ∑ i ∈ (Finset.univ.erase p.1.1).erase j_max,
                ((Y.1 i : ℝ) ^ (1 + γ) - (β.1 i : ℝ) ^ (1 + γ))
              ≤ ∑ _ ∈ (Finset.univ.erase p.1.1).erase j_max, (a₀ : ℝ) ^ 2 :=
                Finset.sum_le_sum hrem_le
            _ = (((Finset.univ.erase p.1.1).erase j_max).card : ℝ) * (a₀ : ℝ) ^ 2 := by simp
            _ ≤ (n : ℝ) * (a₀ : ℝ) ^ 2 := by
              have hcard_le : ((Finset.univ.erase p.1.1).erase j_max).card ≤ n :=
                (Finset.card_le_univ _).trans (by simp)
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (sq_nonneg _)
        have hL_split : lyapunovFun γ Y - lyapunovFun γ β =
            ((Y.1 j_max : ℝ) ^ (1 + γ) - (β.1 j_max : ℝ) ^ (1 + γ)) +
              ((Y.1 p.1.1 : ℝ) ^ (1 + γ)) +
              ∑ i ∈ (Finset.univ.erase p.1.1).erase j_max,
                ((Y.1 i : ℝ) ^ (1 + γ) - (β.1 i : ℝ) ^ (1 + γ)) := by
          rw [lyapunovFun_def, lyapunovFun_def, ← Finset.sum_sub_distrib,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p.1.1),
            ← Finset.add_sum_erase (Finset.univ.erase p.1.1) _
              (Finset.mem_erase.mpr ⟨hl'_ne_j.symm, Finset.mem_univ j_max⟩),
            hself_zero, Nat.cast_zero, Real.zero_rpow (ne_of_gt (by linarith)), sub_zero]
          ring
        have hτ_le : ε * (piSplitExcDelta f β p : ℝ) ≤ ε * (1 + (a₀ : ℝ)) := by
          have hcast : (piSplitExcDelta f β p : ℝ) ≤ 1 + (a₀ : ℝ) := by exact_mod_cast hD.2
          exact mul_le_mul_of_nonneg_left hcast hε.le
        dsimp only [G]
        linarith
      · simp
    have hind_int : Integrable (fun p : SplitExcOmega n ↦
        if p.1.1 = l₀ then G (p.1.2, p.2) else 0) (splitExcLaw νA νB νS β) := by
      let S_l0 : Set (SplitExcOmega n) := {p | p.1.1 = l₀}
      have hS_meas : MeasurableSet S_l0 :=
        (measurable_fst.comp measurable_fst) (measurableSet_singleton l₀)
      have h1 := hG_int.indicator hS_meas
      have heq : S_l0.indicator (fun p : SplitExcOmega n ↦ G (p.1.2, p.2)) =
          fun p ↦ if p.1.1 = l₀ then G (p.1.2, p.2) else 0 := by
        ext p
        by_cases hp : p.1.1 = l₀ <;> simp [S_l0, Set.indicator, hp]
      rwa [← heq]
    have hle_int := integral_mono_ae hcomb_int hind_int hae_bound
    have hS_meas : MeasurableSet {p : SplitExcOmega n | p.1.1 = l₀} :=
      (measurable_fst.comp measurable_fst) (measurableSet_singleton l₀)
    have hind_eq : ∫ p : SplitExcOmega n, (if p.1.1 = l₀ then G (p.1.2, p.2) else 0)
          ∂(splitExcLaw νA νB νS β) =
        ∫ p in {p : SplitExcOmega n | p.1.1 = l₀}, G (p.1.2, p.2) ∂(splitExcLaw νA νB νS β) := by
      rw [← integral_indicator hS_meas]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      by_cases hp : p.1.1 = l₀ <;> simp [Set.indicator, hp]
    rw [hind_eq, setIntegral_splitExc_indep_l0 νA νB νS β l₀ G hG_int] at hle_int
    have hG_eval : ∫ z : (ℕ × (Fin n → ℕ)) × ℝ,
          (∫ w : ExcOmega n, G (z, w) ∂(excLaw νA νS))
          ∂((slotNoiseMeasure νA νS).prod νB) =
        (n : ℝ) * EA2 + 2 * (1 + EA2) * EA2 + ε * (1 + lam νA) - (β.1 j_max : ℝ) ^ γ := by
      have hterm_int : ∀ r : ℕ, Integrable (fun w : ExcOmega n ↦ ((w r).1 : ℝ) ^ 2)
          (excLaw νA νS) := fun r ↦
        (measurePreserving_exc_arr_split νA νS r).integrable_comp_of_integrable hA_int
      have hterm_eq : ∀ r : ℕ, ∫ w : ExcOmega n, ((w r).1 : ℝ) ^ 2 ∂(excLaw νA νS) = EA2 :=
        fun r ↦ integral_comp_measurePreserving_split (measurePreserving_exc_arr_split νA νS r)
          (fun a : ℕ ↦ (a : ℝ) ^ 2) (measurable_of_countable _).aestronglyMeasurable
      have hP2 : (excLaw νA νS).real Set.univ = 1 := by simp [Measure.real_def]
      have hinner : ∀ z : (ℕ × (Fin n → ℕ)) × ℝ,
          ∫ w : ExcOmega n, G (z, w) ∂(excLaw νA νS) =
            ((n : ℝ) + 2 * (1 + EA2)) * (z.1.1 : ℝ) ^ 2 +
              ε * (1 + (z.1.1 : ℝ)) - (β.1 j_max : ℝ) ^ γ := fun z ↦ by
        have hs_int : Integrable (fun w : ExcOmega n ↦
            2 * (z.1.1 : ℝ) * ∑ r ∈ Finset.range z.1.1, ((w r).1 : ℝ) ^ 2) (excLaw νA νS) :=
          (MeasureTheory.integrable_finsetSum (Finset.range z.1.1) fun r _ ↦
            hterm_int r).const_mul _
        have hG_rw : (fun w : ExcOmega n ↦ G (z, w)) = fun w ↦
            ((n : ℝ) * (z.1.1 : ℝ) ^ 2 + 2 * (z.1.1 : ℝ) ^ 2 +
              ε * (1 + (z.1.1 : ℝ)) - (β.1 j_max : ℝ) ^ γ) +
              2 * (z.1.1 : ℝ) * ∑ r ∈ Finset.range z.1.1, ((w r).1 : ℝ) ^ 2 := by
          funext w
          dsimp only [G]
          ring
        rw [hG_rw, integral_add (integrable_const _) hs_int, integral_const, smul_eq_mul, hP2,
          one_mul, integral_const_mul, MeasureTheory.integral_finsetSum _ fun r _ ↦ hterm_int r]
        simp_rw [hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      simp_rw [hinner]
      have hmp_z : MeasurePreserving (fun z : (ℕ × (Fin n → ℕ)) × ℝ ↦ z.1.1)
          ((slotNoiseMeasure νA νS).prod νB) νA := by
        have h1 : MeasurePreserving (fun z : (ℕ × (Fin n → ℕ)) × ℝ ↦ z.1)
            ((slotNoiseMeasure νA νS).prod νB) (slotNoiseMeasure νA νS) :=
          MeasureTheory.measurePreserving_fst
        have h2 : MeasurePreserving (fun r : ℕ × (Fin n → ℕ) ↦ r.1)
            (slotNoiseMeasure νA νS) νA := by
          rw [slotNoiseMeasure_def]
          exact MeasureTheory.measurePreserving_fst
        exact h2.comp h1
      have hz2 : Integrable (fun z : (ℕ × (Fin n → ℕ)) × ℝ ↦ (z.1.1 : ℝ) ^ 2)
          ((slotNoiseMeasure νA νS).prod νB) := hmp_z.integrable_comp_of_integrable hA_int
      have hz1 : Integrable (fun z : (ℕ × (Fin n → ℕ)) × ℝ ↦ (z.1.1 : ℝ))
          ((slotNoiseMeasure νA νS).prod νB) := hmp_z.integrable_comp_of_integrable hA1
      have hz2_eq : ∫ z : (ℕ × (Fin n → ℕ)) × ℝ, (z.1.1 : ℝ) ^ 2
            ∂((slotNoiseMeasure νA νS).prod νB) = EA2 :=
        integral_comp_measurePreserving_split hmp_z (fun a : ℕ ↦ (a : ℝ) ^ 2)
          (measurable_of_countable _).aestronglyMeasurable
      have hz1_eq : ∫ z : (ℕ × (Fin n → ℕ)) × ℝ, (z.1.1 : ℝ)
            ∂((slotNoiseMeasure νA νS).prod νB) = lam νA :=
        (integral_comp_measurePreserving_split hmp_z (fun a : ℕ ↦ (a : ℝ))
          (measurable_of_countable _).aestronglyMeasurable).trans (lam_def νA).symm
      have hP0 : ((slotNoiseMeasure νA νS).prod νB).real Set.univ = 1 := by
        simp [Measure.real_def]
      let f_z1 : ((ℕ × (Fin n → ℕ)) × ℝ) → ℝ := fun z ↦
        ((n : ℝ) + 2 * (1 + EA2)) * (z.1.1 : ℝ) ^ 2
      let f_z2 : ((ℕ × (Fin n → ℕ)) × ℝ) → ℝ := fun z ↦ ε * (1 + (z.1.1 : ℝ))
      let f_z3 : ((ℕ × (Fin n → ℕ)) × ℝ) → ℝ := fun _ ↦ (β.1 j_max : ℝ) ^ γ
      have hf1_int : Integrable f_z1 ((slotNoiseMeasure νA νS).prod νB) := hz2.const_mul _
      have hf2_int : Integrable f_z2 ((slotNoiseMeasure νA νS).prod νB) :=
        ((integrable_const _).add hz1).const_mul ε
      have hf3_int : Integrable f_z3 ((slotNoiseMeasure νA νS).prod νB) := integrable_const _
      have hsub_z : ∫ z, (f_z1 z + f_z2 z) - f_z3 z ∂((slotNoiseMeasure νA νS).prod νB) =
          ∫ z, f_z1 z ∂((slotNoiseMeasure νA νS).prod νB) +
            ∫ z, f_z2 z ∂((slotNoiseMeasure νA νS).prod νB) -
            ∫ z, f_z3 z ∂((slotNoiseMeasure νA νS).prod νB) := by
        have h12 : Integrable (fun z ↦ f_z1 z + f_z2 z) ((slotNoiseMeasure νA νS).prod νB) :=
          hf1_int.add hf2_int
        rw [integral_sub h12 hf3_int, integral_add hf1_int hf2_int]
      have hf1_eq : ∫ z, f_z1 z ∂((slotNoiseMeasure νA νS).prod νB) =
          ((n : ℝ) + 2 * (1 + EA2)) * EA2 := by
        dsimp only [f_z1]
        rw [integral_const_mul, hz2_eq]
      have hf2_eq : ∫ z, f_z2 z ∂((slotNoiseMeasure νA νS).prod νB) = ε * (1 + lam νA) := by
        dsimp only [f_z2]
        rw [integral_const_mul, integral_add (integrable_const _) hz1, integral_const, smul_eq_mul,
          hP0, one_mul, hz1_eq]
      have hf3_eq : ∫ z, f_z3 z ∂((slotNoiseMeasure νA νS).prod νB) = (β.1 j_max : ℝ) ^ γ := by
        dsimp only [f_z3]
        rw [integral_const, smul_eq_mul, hP0, one_mul]
      change ∫ z, (f_z1 z + f_z2 z) - f_z3 z ∂((slotNoiseMeasure νA νS).prod νB) = _
      rw [hsub_z, hf1_eq, hf2_eq, hf3_eq]
      ring
    rw [hG_eval] at hle_int
    have hnonpos : ((liKernel β) {l₀}).toReal *
        ((n : ℝ) * EA2 + 2 * (1 + EA2) * EA2 + ε * (1 + lam νA) - (β.1 j_max : ℝ) ^ γ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
        (by dsimp only [K_split] at hK_lt_pow; linarith)
    rw [integral_add hφ2_int (hψ2_int.const_mul ε), integral_const_mul] at hle_int
    linarith

/-- Explicit-parameter form of the $\mathcal{F}^\xi_{\tau_k^S}$ sampled-chain negative drift
for PI-Split under $\lambda < \sum_{i=1}^n \mu_i$ and $n \ge 2$. -/
theorem piSplit_drift_at_params {n smax : ℕ} (hn : 2 ≤ n) (hsmax : 1 ≤ smax)
    (νA : Measure ℕ) (νB : Measure ℝ) (νS : Fin n → Measure ℕ)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f)
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) νA)
    {γ ε u C_rrw C_set : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε : 0 < ε) (hu_gt : (smax : ℝ) ^ 2 < u) (hC_rrw_nn : 0 ≤ C_rrw)
    (hC_rrw : ∀ i : Fin n,
      (16 * (sigmaASq νA + sigmaSSq νS i) +
        8 * Real.sqrt (sigmaASq νA + sigmaSSq νS i) * max 0 (lam νA - mu νS i)) ^
          ((1 + γ) / 2) ≤ C_rrw)
    (hγ_neg : ∀ j : Fin n,
      (max 0 (lam νA - mu νS j)) ^ (1 + γ) - ∑ i ∈ Finset.univ.erase j, mu νS i ≤ -2 * ε)
    (hu_neg : ∀ x : ℝ, u / (smax : ℝ) < x →
      ε * x - 2 * ε * x ^ (1 + γ) + C_rrw * x ^ ((3 : ℝ) / 4 * (1 + γ)) +
        ((n : ℝ) - 1) * (smax : ℝ) * x ^ γ < 0)
    (hC_set_pi : (n : ℝ) * ((smax : ℝ) * u +
      (ε * u +
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
          (fun i : Fin n ↦ (max 0 (lam νA - mu νS i)) ^ (1 + γ))) * u ^ (1 + γ) +
        C_rrw * u ^ ((3 : ℝ) / 4 * (1 + γ))) ^ (1 / γ)) < C_set)
    (hC_set_split : (n : ℝ) * ((n : ℝ) * (∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) +
      2 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) * (∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) +
      ε * (1 + lam νA) + 1) ^ (1 / γ) < C_set)
    (k : ℕ) {α : FullState n} (hα : α ∈ reachableSet (piSplitFullKernel νA νB νS f)) :
    let P := piSplitPathLaw νA νB νS f hf α
    let A := piSplitFiniteSet νA νB νS f C_set
    let m := (isStoppingTime_tauSeq_xi n k).measurableSpace
    P[(fun ω : ℕ → FullState n ↦
          (lyapunovFun γ (sampledChain n (k + 1) ω) - lyapunovFun γ (sampledChain n k ω)) *
            (if (k : WithTop ℕ) < sigmaSample A ω then (1 : ℝ) else 0)) | m] ≤ᵐ[P]
      fun ω ↦ -ε *
        P[(fun ω' : ℕ → FullState n ↦
            (((WithTop.untopD 0 (tauSeq n (k + 1) ω') : ℕ) : ℝ) -
              ((WithTop.untopD 0 (tauSeq n k ω') : ℕ) : ℝ)) *
              (if (k : WithTop ℕ) < sigmaSample A ω' then (1 : ℝ) else 0)) | m] ω := by
  let _ := isMarkovKernel_piSplitFullKernel νA νB νS f hf
  have hA1 := integrable_a_of_a_sq νA hA_int
  have hτ0_ae : ∀ β : FullState n,
      ∀ᵐ η ∂(TauCeti.Probability.markovChainLaw (Measure.dirac β)
        (piSplitFullKernel νA νB νS f)), tau0 n η ≠ ⊤ := fun β ↦ by
    rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf β]
    filter_upwards [ae_isValidPISplitPath_piSplitPathLaw νA νB νS hf hS_supp β] with η hη
    exact tau0_ne_top_of_isValidPISplitPath hn hf hη
  have hτ_ae : ∀ m : ℕ,
      ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α)
        (piSplitFullKernel νA νB νS f)), tauSeq n m ω ≠ ⊤ := fun m ↦ by
    rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf α]
    filter_upwards [ae_isValidPISplitPath_piSplitPathLaw νA νB νS hf hS_supp α] with ω hω
    exact tauSeq_ne_top_of_isValidPISplitPath hn hf hω m
  have hY_mem_ae :
      ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α)
        (piSplitFullKernel νA νB νS f)), sampledChain n k ω ∈ changeSet n := by
    rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf α]
    filter_upwards [ae_isValidPISplitPath_piSplitPathLaw νA νB νS hf hS_supp α] with ω hω
    exact sampledChain_mem_changeSet_of_isValidPISplitPath hn hf hω k
  have hreach_ae :
      ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α)
        (piSplitFullKernel νA νB νS f)),
        ∀ t : ℕ, ω t ∈ reachableSet (piSplitFullKernel νA νB νS f) := by
    rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf α]
    exact ae_mem_reachableSet_piSplitPathLaw νA νB νS hf hα
  have hsq_k : Integrable (fun ω : ℕ → FullState n ↦
        (max (maxQueue (sampledChain n k ω).1) 1 : ℝ) ^ 2)
      (TauCeti.Probability.markovChainLaw (Measure.dirac α)
        (piSplitFullKernel νA νB νS f)) := by
    rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf α]
    exact (piSplitPathLaw_sampledChain_second_moment_le hn νA νB νS hf hS_supp hA_int α k).1
  have hsq_k1 : Integrable (fun ω : ℕ → FullState n ↦
        (max (maxQueue (sampledChain n (k + 1) ω).1) 1 : ℝ) ^ 2)
      (TauCeti.Probability.markovChainLaw (Measure.dirac α)
        (piSplitFullKernel νA νB νS f)) := by
    rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf α]
    exact (piSplitPathLaw_sampledChain_second_moment_le hn νA νB νS hf hS_supp hA_int α (k + 1)).1
  have hLYk := integrable_lyapunovFun_sampledChain_of_sq hγ0 hγ1 hsq_k
  have hLYk1 := integrable_lyapunovFun_sampledChain_of_sq hγ0 hγ1 hsq_k1
  have hΔ := integrable_tauSeq_sub_of_step (piSplitFullKernel νA νB νS f) α
    (C_τ := 1 + lam νA) hτ0_ae hτ_ae
    (fun β ↦ by
      rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf β]
      exact piSplitPathLaw_tau0_integrable hn νA νB νS hf hS_supp hA1 β) k hsq_k
  have hsingle : ∀ β ∈ (reachableSet (piSplitFullKernel νA νB νS f) ∩ changeSet n) \
        piSplitFiniteSet νA νB νS f C_set,
      ∀ l₀ : Fin n,
        ∫ η in {η : ℕ → FullState n | (η 1).2 = l₀},
            (lyapunovFun γ (sampledChain n 0 η) - lyapunovFun γ β)
            ∂(TauCeti.Probability.markovChainLaw (Measure.dirac β)
              (piSplitFullKernel νA νB νS f)) ≤
          -ε * ∫ η in {η : ℕ → FullState n | (η 1).2 = l₀},
            ((WithTop.untopD 0 (tau0 n η) : ℕ) : ℝ)
            ∂(TauCeti.Probability.markovChainLaw (Measure.dirac β)
              (piSplitFullKernel νA νB νS f)) := by
    rintro β ⟨⟨hβ_reach, hβ_chg⟩, hβ_notA⟩ l₀
    have hβ_out : β ∉ lyapunovBall C_set := fun hball ↦
      hβ_notA ((mem_piSplitFiniteSet_iff _ _ _ _ _ _).mpr ⟨hβ_reach, hball⟩)
    rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf β]
    exact piSplitPathLaw_single_excursion_set_drift hn hsmax νA νB νS hf hS_supp hA_int
      hγ0 hγ1 hε hu_gt hC_rrw_nn hC_rrw hγ_neg hu_neg hC_set_pi hC_set_split
      hβ_chg hβ_out l₀
  dsimp only
  rw [piSplitPathLaw_eq_markovChainLaw νA νB νS f hf α]
  exact condExp_sampledChain_drift_of_single_excursion (piSplitFullKernel νA νB νS f)
    hτ0_ae (hτ_ae k) hY_mem_ae hreach_ae hLYk hLYk1 hΔ hsingle

/-- Sampled-chain Lyapunov drift lemma for PI-Split: under $\lambda < \sum_{i=1}^n \mu_i$ and
$n \ge 2$, there exist $\gamma \in (0, 1]$, $\varepsilon > 0$, and a finite nonempty set
$A^S \subseteq \mathcal{A}^S$ such that the sampled PI-Split chain satisfies negative
$\mathcal{F}^\xi_{\tau_k^S}$-conditional drift outside $A^S$. -/
theorem piSplit_lem_drift {n smax : ℕ} (hn : 2 ≤ n) (hsmax : 1 ≤ smax)
    (νA : Measure ℕ) (νB : Measure ℝ) (νS : Fin n → Measure ℕ)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f)
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) νA)
    (hsub : lam νA < ∑ i : Fin n, mu νS i) :
    ∃ (γ ε : ℝ) (A : Set (FullState n)),
      0 < γ ∧ γ ≤ 1 ∧ 0 < ε ∧ A.Finite ∧ A.Nonempty ∧
      A ⊆ reachableSet (piSplitFullKernel νA νB νS f) ∧
      ∀ (k : ℕ) {α : FullState n}, α ∈ reachableSet (piSplitFullKernel νA νB νS f) →
        let P := piSplitPathLaw νA νB νS f hf α
        let m := (isStoppingTime_tauSeq_xi n k).measurableSpace
        P[(fun ω : ℕ → FullState n ↦
              (lyapunovFun γ (sampledChain n (k + 1) ω) - lyapunovFun γ (sampledChain n k ω)) *
                (if (k : WithTop ℕ) < sigmaSample A ω then (1 : ℝ) else 0)) | m] ≤ᵐ[P]
          fun ω ↦ -ε *
            P[(fun ω' : ℕ → FullState n ↦
                (((WithTop.untopD 0 (tauSeq n (k + 1) ω') : ℕ) : ℝ) -
                  ((WithTop.untopD 0 (tauSeq n k ω') : ℕ) : ℝ)) *
                  (if (k : WithTop ℕ) < sigmaSample A ω' then (1 : ℝ) else 0)) | m] ω := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨γ, ε, u, C_rrw, C_set, hγ0, hγ1, hε, hu_gt, hC_rrw_nn, hC_set_nn, hC_rrw, hγ_neg,
    hu_neg, hC_set_pi, hC_set_split⟩ := exists_piDriftParams hn hsmax νA νS hS_supp hsub
  refine ⟨γ, ε, piSplitFiniteSet νA νB νS f C_set, hγ0, hγ1, hε,
    finite_piSplitFiniteSet νA νB νS f C_set,
    nonempty_piSplitFiniteSet νA νB νS hf hA_zero hS_supp hC_set_nn.le,
    piSplitFiniteSet_subset_reachableSet νA νB νS f C_set, fun k α hα ↦ ?_⟩
  exact piSplit_drift_at_params hn hsmax νA νB νS hf hS_supp hA_int hγ0 hγ1 hε hu_gt hC_rrw_nn
    hC_rrw hγ_neg hu_neg hC_set_pi hC_set_split k hα

end Papers.arxiv_2103_12140
