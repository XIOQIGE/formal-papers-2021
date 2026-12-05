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

public import Papers.arxiv_2103_12140.DriftPI
public import PaperLib.Probability.MarkovChain.SetReturnRecurrence
import TauCeti.Probability.MarkovChain.ClosedClass
import TauCeti.Probability.MarkovChain.Equilibrium

/-!
# Stability of the Persistent-Idle Policy (Theorem 3.2)

Formalization of Theorem 3.2 of `arXiv:2103.12140v1`: under $\lambda < \sum_{i=1}^n \mu_i$
(together with $\mathbb{P}(a(1) = 0) > 0$, $\mathbb{E}[a(1)^2] < \infty$, and
$1 \le s_i(1) \le s_{\max}$ a.s.), the restricted PI Markov chain on $\mathcal{A}$ is positive
recurrent, admits a unique stationary probability distribution $\pi_X$, and satisfies
$\mathbb{P}_\alpha(X(t) \in B) \to \pi_X(B)$ as $t \to \infty$ for all $\alpha \in \mathcal{A}$
and $B \subseteq \mathcal{A}$.

## Main declarations

* `meanSetReturnTime_lt_top_of_sampled_drift`: Generic finite mean set-return time criterion from
  sampled-chain $\mathcal{F}^{\xi}_{\tau_k}$ Lyapunov drift (Eq. (25)–(50), with the corrected
  telescoping bound for $\tau_{m \wedge \sigma} - \tau_0$).
* `tendsto_pow_apply_of_invariant`: Ergodic convergence of $t$-step probabilities on countable
  spaces for any invariant probability measure of an aperiodic Markov kernel.
* `pi_stability_one`: Stability of the single-server PI chain ($n = 1$) via Foster's criterion.
* `pi_stability_theorem`: **Theorem 3.2** for all $n \ge 1$.

## Source correspondence

* `main.tex` (`arXiv:2103.12140v1`), Section 3.3, Theorem 3.2, Eq. (13)–(14), Eq. (25), and
  Eq. (38)–(50).

## Formalization notes

* `main.tex:792` omits $-\tau_0$ when telescoping $\sum_{k=0}^{m-1}(\tau_{k+1}-\tau_k)
  \mathbf{1}_{\{k<\sigma\}} = \tau_{m \wedge \sigma} - \tau_0$. Here we carry the exact
  $-\tau_0$ term through `meanSetReturnTime_lt_top_of_sampled_drift`, yielding
  $\mathbb{E}_{\alpha}[\tau_\sigma] \le \mathbb{E}_{\alpha}[\tau_0] +
  \mathbb{E}_{\alpha}[\mathcal{L}(Y_0)] / \varepsilon < \infty$.
-/

public section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2103_12140

/-! ### Telescoping, measurability, and ergodic convergence helpers -/

private def toENNRealWt (s : WithTop ℕ) : ℝ≥0∞ :=
  match s with
  | ⊤ => ⊤
  | (k : ℕ) => (k : ℝ≥0∞)

private lemma toENNRealWt_top : toENNRealWt ⊤ = ⊤ := rfl

private lemma toENNRealWt_some (k : ℕ) : toENNRealWt (WithTop.some k) = (k : ℝ≥0∞) := rfl

private lemma toENNRealWt_mono : Monotone toENNRealWt := by
  intro a b hab
  cases a with
  | top => cases b with
    | top => exact le_rfl
    | coe _ => exact absurd hab (by simp)
  | coe m => cases b with
    | top => exact le_top
    | coe n => exact Nat.cast_le.mpr (WithTop.coe_le_coe.mp hab)

private lemma toENNRealWt_eq_recTopCoe (s : WithTop ℕ) :
    toENNRealWt s = s.recTopCoe ⊤ (fun k ↦ (k : ℝ≥0∞)) := by
  cases s with
  | top => rfl
  | coe _ => rfl

private def truncIdx (s : WithTop ℕ) (m : ℕ) : ℕ :=
  match s with
  | ⊤ => m
  | (t : ℕ) => min m t

private lemma truncIdx_le (s : WithTop ℕ) (m : ℕ) : truncIdx s m ≤ m := by
  cases s with
  | top => exact le_rfl
  | coe t => exact min_le_left m t

private lemma truncIdx_mono (s : WithTop ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    truncIdx s m₁ ≤ truncIdx s m₂ := by
  cases s with
  | top => exact h
  | coe t => exact min_le_min_right t h

private lemma sum_range_sub_indicator_lt (a : ℕ → ℝ) (s : WithTop ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m,
        (a (k + 1) - a k) * (if (k : WithTop ℕ) < s then (1 : ℝ) else 0) =
      a (truncIdx s m) - a 0 := by
  induction m with
  | zero => cases s <;> simp [truncIdx]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hlt : (m : WithTop ℕ) < s
    · have hidx_m : truncIdx s m = m := by
        cases s with
        | top => rfl
        | coe t => exact min_eq_left (WithTop.coe_lt_coe.mp hlt).le
      have hidx_succ : truncIdx s (m + 1) = m + 1 := by
        cases s with
        | top => rfl
        | coe t => exact min_eq_left (WithTop.coe_lt_coe.mp hlt)
      simp only [hlt, ↓reduceIte, mul_one, hidx_m, hidx_succ]
      ring
    · have hidx_eq : truncIdx s (m + 1) = truncIdx s m := by
        cases s with
        | top => exact absurd (WithTop.coe_lt_top m) hlt
        | coe t =>
          have htm : t ≤ m := WithTop.coe_le_coe.mp (not_lt.mp hlt)
          simp [truncIdx, min_eq_right htm, min_eq_right (Nat.le_succ_of_le htm)]
      simp only [hlt, ↓reduceIte, mul_zero, add_zero, hidx_eq]

private lemma measurable_untopD_tauSeq' (n k : ℕ) :
    Measurable (fun ω : ℕ → FullState n ↦ WithTop.untopD 0 (tauSeq n k ω)) :=
  (measurable_of_countable (WithTop.untopD (0 : ℕ))).comp
    ((isStoppingTime_tauSeq n k).measurable.mono
      (isStoppingTime_tauSeq n k).measurableSpace_le le_rfl)

private lemma measurable_sampledChain' (n k : ℕ) : Measurable (sampledChain n k) := by
  intro s _
  have heq : sampledChain n k ⁻¹' s =
      ⋃ t : ℕ, {ω : ℕ → FullState n | WithTop.untopD 0 (tauSeq n k ω) = t} ∩
        {ω : ℕ → FullState n | ω t ∈ s} := by
    ext ω
    simp [sampledChain_def]
  rw [heq]
  exact MeasurableSet.iUnion fun t ↦
    (measurable_untopD_tauSeq' n k (measurableSet_singleton t)).inter
      ((measurable_pi_apply t) (Set.to_countable s).measurableSet)

private lemma measurable_sigmaSample {n : ℕ} (A : Set (FullState n)) :
    Measurable (sigmaSample A) := by
  intro s _
  have hsing : ∀ t : WithTop ℕ, MeasurableSet {ω : ℕ → FullState n | sigmaSample A ω = t} := by
    intro t
    cases t with
    | top =>
      have heq : {ω : ℕ → FullState n | sigmaSample A ω = ⊤} =
          ⋂ j : ℕ, sampledChain n j ⁻¹' Aᶜ := by
        ext ω
        simp [sigmaSample_def, MeasureTheory.hittingAfter_eq_top_iff]
      rw [heq]
      exact MeasurableSet.iInter fun j ↦
        (measurable_sampledChain' n j) (Set.to_countable Aᶜ).measurableSet
    | coe k =>
      have hnot : {ω : ℕ → FullState n | sigmaSample A ω = WithTop.some k} =
          (⋂ j ∈ Finset.range k, sampledChain n j ⁻¹' Aᶜ) ∩ sampledChain n k ⁻¹' A := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
          Set.mem_preimage, Set.mem_compl_iff]
        rw [sigmaSample_def]
        constructor
        · intro h
          have hne : hittingAfter (fun r (x : ℕ → FullState n) ↦ sampledChain n r x) A 0 ω ≠
              ⊤ := by
            simp [h]
          have hmem := MeasureTheory.hittingAfter_mem_set_of_ne_top hne
          have hun :
              (hittingAfter (fun r (x : ℕ → FullState n) ↦ sampledChain n r x) A 0 ω).untopA =
                k := by
            rw [WithTop.untopA_eq_untop hne, ← WithTop.coe_inj, WithTop.coe_untop, h]
          rw [hun] at hmem
          exact ⟨fun j hjk ↦ MeasureTheory.notMem_of_lt_hittingAfter
            (h ▸ WithTop.coe_lt_coe.mpr hjk) (Nat.zero_le j), hmem⟩
        · rintro ⟨hnotA, hmem⟩
          have hle := MeasureTheory.hittingAfter_le_of_mem
            (u := fun r (x : ℕ → FullState n) ↦ sampledChain n r x) (Nat.zero_le k) hmem
          obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp
            (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
          have hd_le : d ≤ k := WithTop.coe_le_coe.mp (hd ▸ hle)
          have hd_eq : d = k := by
            by_contra hne
            have hmem_d := MeasureTheory.hittingAfter_mem_set_of_ne_top
              (u := fun r (x : ℕ → FullState n) ↦ sampledChain n r x) (n := 0) (ω := ω)
              (by rw [← hd]; exact WithTop.coe_ne_top)
            have hun : (hittingAfter (fun r (x : ℕ → FullState n) ↦ sampledChain n r x)
                A 0 ω).untopA = d := by
              rw [WithTop.untopA_eq_untop (by rw [← hd]; exact WithTop.coe_ne_top),
                ← WithTop.coe_inj, WithTop.coe_untop, ← hd]
            rw [hun] at hmem_d
            exact hnotA d (by omega) hmem_d
          rw [← hd, hd_eq]
      change MeasurableSet {ω : ℕ → FullState n | sigmaSample A ω = WithTop.some k}
      rw [hnot]
      exact (Finset.measurableSet_biInter _ fun j _ ↦
        (measurable_sampledChain' n j) (Set.to_countable Aᶜ).measurableSet).inter
        ((measurable_sampledChain' n k) (Set.to_countable A).measurableSet)
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable s) fun t _ ↦ hsing t

private lemma lt_sigmaSample_iff' {n : ℕ} (A : Set (FullState n)) (k : ℕ) (ω : ℕ → FullState n) :
    (k : WithTop ℕ) < sigmaSample A ω ↔
      ∀ j ∈ Finset.range (k + 1), sampledChain n j ω ∉ A := by
  rw [sigmaSample_def, ← not_le]
  change ¬ hittingAfter (fun r (x : ℕ → FullState n) ↦ sampledChain n r x) A 0 ω ≤
      WithTop.some k ↔ _
  rw [MeasureTheory.hittingAfter_le_iff]
  simp [Finset.mem_range]

private lemma measurableSet_lt_sigmaSample {n : ℕ} (A : Set (FullState n)) (k : ℕ) :
    MeasurableSet {ω : ℕ → FullState n | (k : WithTop ℕ) < sigmaSample A ω} := by
  have heq : {ω : ℕ → FullState n | (k : WithTop ℕ) < sigmaSample A ω} =
      ⋂ j ∈ Finset.range (k + 1), sampledChain n j ⁻¹' Aᶜ := by
    ext ω
    simp [lt_sigmaSample_iff']
  rw [heq]
  exact Finset.measurableSet_biInter _ fun j _ ↦
    (measurable_sampledChain' n j) (Set.to_countable Aᶜ).measurableSet

private lemma lintegral_toENNRealWt_eq_tsum_lt {n : ℕ} (A : Set (FullState n))
    (P : Measure (ℕ → FullState n)) :
    ∫⁻ ω, toENNRealWt (sigmaSample A ω) ∂P =
      ∑' k : ℕ, P {ω | (k : WithTop ℕ) < sigmaSample A ω} := by
  let f : ℕ → (ℕ → FullState n) → ℝ≥0∞ := fun k ↦
    {ω | (k : WithTop ℕ) < sigmaSample A ω}.indicator (fun _ ↦ 1)
  have hf_meas : ∀ k : ℕ, Measurable (f k) := fun k ↦
    measurable_const.indicator (measurableSet_lt_sigmaSample A k)
  have hterm : ∀ k : ℕ, P {ω | (k : WithTop ℕ) < sigmaSample A ω} = ∫⁻ ω, f k ω ∂P := fun k ↦ by
    rw [lintegral_indicator (measurableSet_lt_sigmaSample A k), setLIntegral_const, one_mul]
  simp_rw [hterm]
  rw [← lintegral_tsum fun k ↦ (hf_meas k).aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  cases hσ : sigmaSample A ω with
  | top =>
    have h1 : ∀ k : ℕ, f k ω = 1 := fun k ↦ Set.indicator_of_mem (by simp [hσ]) _
    simp_rw [h1]
    simp [toENNRealWt_top]
  | coe s =>
    have hlt : ∀ k : ℕ, (k : WithTop ℕ) < (s : WithTop ℕ) ↔ k < s := fun k ↦
      WithTop.coe_lt_coe
    have hsplit : ∀ k : ℕ, f k ω = if k < s then 1 else 0 := fun k ↦ by
      dsimp only [f]
      simp [hσ, hlt, Set.indicator]
    simp_rw [hsplit]
    rw [tsum_eq_sum (s := Finset.range s) fun k hk ↦ by
      rw [Finset.mem_range] at hk; simp [hk]]
    have hsum : ∑ k ∈ Finset.range s, (if k < s then (1 : ℝ≥0∞) else 0) = s := by
      rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦
        absurd (Finset.mem_range.mp hk) h]
      simp
    rw [hsum, toENNRealWt_some]

private lemma tauA_le_tauSigma_of_ne_top {n : ℕ} {A : Set (FullState n)} {ω : ℕ → FullState n}
    (hσ : sigmaSample A ω ≠ ⊤)
    (hτ : ∀ k : ℕ, tauSeq n k ω ≠ ⊤) :
    tauA A ω ≤ tauSigma A ω := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hσ
  obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp (hτ s)
  have hT_ge1 : 1 ≤ T := by
    have h1 := add_one_le_tauSeq n s ω
    rw [← hT] at h1
    exact (Nat.le_add_left 1 s).trans (WithTop.coe_le_coe.mp h1)
  have hs_mem : sampledChain n s ω ∈ A := by
    have hne : hittingAfter (fun r (x : ℕ → FullState n) ↦ sampledChain n r x) A 0 ω ≠ ⊤ := by
      rw [← sigmaSample_def]; exact hσ
    have hm := MeasureTheory.hittingAfter_mem_set_of_ne_top hne
    have hun : (hittingAfter (fun r (x : ℕ → FullState n) ↦ sampledChain n r x) A 0 ω).untopA =
        s := by
      rw [WithTop.untopA_eq_untop hne, ← WithTop.coe_inj, WithTop.coe_untop,
        ← sigmaSample_def, ← hs]
    rwa [hun] at hm
  have hωT_eq : ω T = sampledChain n s ω := by
    rw [sampledChain_def, ← hT]
    rfl
  rw [tauSigma_coe hs.symm, ← hT, tauA_def]
  exact MeasureTheory.hittingAfter_le_of_mem (u := fun t (x : ℕ → FullState n) ↦ x t)
    hT_ge1 (hωT_eq ▸ hs_mem)

/-- Ergodic convergence of $t$-step transition probabilities on a countable space for any invariant
probability measure of an aperiodic Markov kernel. -/
theorem tendsto_pow_apply_of_invariant {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    [κ.IsIrreducible Measure.count] (haper : κ.IsAperiodic)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (x : S) (B : Set S) :
    Filter.Tendsto (fun t : ℕ ↦ (κ ^ t) x B) Filter.atTop (nhds (π B)) := by
  have hB : MeasurableSet B := (Set.to_countable B).measurableSet
  have htv : Filter.Tendsto (fun t : ℕ ↦ tvDist ((κ ^ t : Kernel S S) ∘ₘ Measure.dirac x) π)
      Filter.atTop (nhds 0) :=
    ProbabilityTheory.Kernel.Invariant.tendsto_tvDist_pow_comp hπ haper (Measure.dirac x)
  have habs : Filter.Tendsto (fun t : ℕ ↦ |((κ ^ t) x).real B - π.real B|)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htv (fun _ ↦ abs_nonneg _)
      fun t ↦ by
        simpa only [Measure.dirac_bind (κ ^ t).measurable] using
          abs_measureReal_sub_le_tvDist (μ := (κ ^ t) x) (ν := π) hB
  have hreal : Filter.Tendsto (fun t : ℕ ↦ ((κ ^ t) x B).toReal) Filter.atTop
      (nhds (π B).toReal) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (by simpa only [Real.norm_eq_abs, Measure.real_def] using habs)
  exact (ENNReal.tendsto_toReal_iff (fun t ↦ measure_ne_top ((κ ^ t) x) B)
    (measure_ne_top π B)).mp hreal

/-! ### Generic finite mean set-return time criterion from sampled-chain drift -/

/-- Generic finite mean set-return time criterion for a Markov kernel $\kappa$ on `FullState n`
restricted to `reachableSet κ`, deduced from sampled-chain $\mathcal{F}^{\xi}_{\tau_k}$
negative drift (Eq. (25) and Eq. (38)–(50)). -/
theorem meanSetReturnTime_lt_top_of_sampled_drift {n : ℕ}
    (κ : Kernel (FullState n) (FullState n)) [IsMarkovKernel κ]
    (κ_sub : Kernel (reachableSet κ) (reachableSet κ)) [IsMarkovKernel κ_sub]
    (hκ_sub : κ_sub = κ.subtype (measurableSet_reachableSet κ))
    (A : Set (FullState n)) {γ ε : ℝ} (hε : 0 < ε)
    (hτ_ae : ∀ (α : FullState n) (k : ℕ),
      ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α) κ), tauSeq n k ω ≠ ⊤)
    (hτ_lt : ∀ (α : FullState n) (k : ℕ),
      ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α) κ),
        WithTop.untopD 0 (tauSeq n k ω) < WithTop.untopD 0 (tauSeq n (k + 1) ω))
    (hLY_int : ∀ (α : FullState n) (k : ℕ),
      Integrable (fun ω : ℕ → FullState n ↦ lyapunovFun γ (sampledChain n k ω))
        (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ))
    (hΔ_int : ∀ (α : FullState n) (k : ℕ),
      Integrable (fun ω : ℕ → FullState n ↦
          ((WithTop.untopD 0 (tauSeq n (k + 1) ω) : ℕ) : ℝ) -
            ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ))
        (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ))
    (hτ0_int : ∀ (α : FullState n),
      Integrable (fun ω : ℕ → FullState n ↦ ((WithTop.untopD 0 (tau0 n ω) : ℕ) : ℝ))
        (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ))
    (hdrift : ∀ (k : ℕ) {α : FullState n}, α ∈ reachableSet κ →
      (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ)[
          fun ω : ℕ → FullState n ↦
            (lyapunovFun γ (sampledChain n (k + 1) ω) - lyapunovFun γ (sampledChain n k ω)) *
              (if (k : WithTop ℕ) < sigmaSample A ω then (1 : ℝ) else 0) |
          (isStoppingTime_tauSeq_xi n k).measurableSpace] ≤ᵐ[
            TauCeti.Probability.markovChainLaw (Measure.dirac α) κ]
        fun ω ↦ -ε *
          (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ)[
            fun ω' : ℕ → FullState n ↦
              (((WithTop.untopD 0 (tauSeq n (k + 1) ω') : ℕ) : ℝ) -
                ((WithTop.untopD 0 (tauSeq n k ω') : ℕ) : ℝ)) *
                (if (k : WithTop ℕ) < sigmaSample A ω' then (1 : ℝ) else 0) |
            (isStoppingTime_tauSeq_xi n k).measurableSpace] ω) :
    ∀ a ∈ (Subtype.val ⁻¹' A : Set (reachableSet κ)),
      κ_sub.meanSetReturnTime (Subtype.val ⁻¹' A) a < ⊤ := by
  have : IsMarkovKernel (κ.subtype (measurableSet_reachableSet κ)) :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet _).mpr (reachableSet_isClosedSet κ)
  intro a _
  let α := a.1
  let P := TauCeti.Probability.markovChainLaw (Measure.dirac α) κ
  have hα : α ∈ reachableSet κ := a.2
  let indσ : ℕ → (ℕ → FullState n) → ℝ := fun k ω ↦
    if (k : WithTop ℕ) < sigmaSample A ω then (1 : ℝ) else 0
  have hind_meas : ∀ k, Measurable (indσ k) := fun k ↦
    Measurable.ite (measurableSet_lt_sigmaSample A k) measurable_const measurable_const
  have hlhs_int : ∀ k, Integrable (fun ω ↦
      (lyapunovFun γ (sampledChain n (k + 1) ω) - lyapunovFun γ (sampledChain n k ω)) *
        indσ k ω) P := fun k ↦ by
    have hsub := (hLY_int α (k + 1)).sub (hLY_int α k)
    refine hsub.abs.mono' (hsub.aestronglyMeasurable.mul (hind_meas k).aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (by dsimp only [indσ]; split_ifs <;> norm_num)
  have hrhs_int : ∀ k, Integrable (fun ω ↦
      (((WithTop.untopD 0 (tauSeq n (k + 1) ω) : ℕ) : ℝ) -
        ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ)) * indσ k ω) P := fun k ↦ by
    have hsub := hΔ_int α k
    refine hsub.abs.mono' (hsub.aestronglyMeasurable.mul (hind_meas k).aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (by dsimp only [indσ]; split_ifs <;> norm_num)
  have hind_int : ∀ k, Integrable (indσ k) P := fun k ↦
    (integrable_const (1 : ℝ)).mono' (hind_meas k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [indσ]; split_ifs <;> norm_num)
  have hexp_drift : ∀ k,
      ∫ ω, (lyapunovFun γ (sampledChain n (k + 1) ω) - lyapunovFun γ (sampledChain n k ω)) *
          indσ k ω ∂P ≤
        -ε * ∫ ω, (((WithTop.untopD 0 (tauSeq n (k + 1) ω) : ℕ) : ℝ) -
            ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ)) * indσ k ω ∂P := fun k ↦ by
    have hm := (isStoppingTime_tauSeq_xi n k).measurableSpace_le
    have hce_le : ∫ ω in Set.univ,
          (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ)[
            fun ω' ↦ (lyapunovFun γ (sampledChain n (k + 1) ω') -
              lyapunovFun γ (sampledChain n k ω')) *
              (if (k : WithTop ℕ) < sigmaSample A ω' then (1 : ℝ) else 0) |
            (isStoppingTime_tauSeq_xi n k).measurableSpace] ω ∂P ≤
        ∫ ω in Set.univ, -ε *
          (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ)[
            fun ω' ↦ (((WithTop.untopD 0 (tauSeq n (k + 1) ω') : ℕ) : ℝ) -
              ((WithTop.untopD 0 (tauSeq n k ω') : ℕ) : ℝ)) *
              (if (k : WithTop ℕ) < sigmaSample A ω' then (1 : ℝ) else 0) |
            (isStoppingTime_tauSeq_xi n k).measurableSpace] ω ∂P :=
      setIntegral_mono_ae integrable_condExp.integrableOn
        (integrable_condExp.const_mul (-ε)).integrableOn (hdrift k hα)
    rw [setIntegral_condExp hm (hlhs_int k) MeasurableSet.univ,
      integral_const_mul, setIntegral_condExp hm (hrhs_int k) MeasurableSet.univ] at hce_le
    simpa only [Measure.restrict_univ] using hce_le
  have hexp_prob : ∀ k,
      ∫ ω, (lyapunovFun γ (sampledChain n (k + 1) ω) - lyapunovFun γ (sampledChain n k ω)) *
          indσ k ω ∂P ≤
        -ε * ∫ ω, indσ k ω ∂P := fun k ↦ by
    have hmono : ∫ ω, indσ k ω ∂P ≤
        ∫ ω, (((WithTop.untopD 0 (tauSeq n (k + 1) ω) : ℕ) : ℝ) -
          ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ)) * indσ k ω ∂P := by
      refine integral_mono_ae (hind_int k) (hrhs_int k) ?_
      filter_upwards [hτ_lt α k] with ω hlt
      have h1 : (1 : ℝ) ≤ ((WithTop.untopD 0 (tauSeq n (k + 1) ω) : ℕ) : ℝ) -
          ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ) := by
        have : WithTop.untopD 0 (tauSeq n k ω) + 1 ≤ WithTop.untopD 0 (tauSeq n (k + 1) ω) := hlt
        have hc : ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ) + 1 ≤
            ((WithTop.untopD 0 (tauSeq n (k + 1) ω) : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      dsimp only [indσ]
      split_ifs <;> linarith
    exact (hexp_drift k).trans (by nlinarith)
  let L0 := ∫ ω, lyapunovFun γ (sampledChain n 0 ω) ∂P
  let T0 := ∫ ω, ((WithTop.untopD 0 (tau0 n ω) : ℕ) : ℝ) ∂P
  have hLY_trunc_int : ∀ m, Integrable (fun ω ↦
      lyapunovFun γ (sampledChain n (truncIdx (sigmaSample A ω) m) ω)) P := fun m ↦ by
    have hdom_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range (m + 1),
        lyapunovFun γ (sampledChain n k ω)) P :=
      MeasureTheory.integrable_finsetSum _ fun k _ ↦ hLY_int α k
    have hmeas : Measurable (fun ω ↦
        lyapunovFun γ (sampledChain n (truncIdx (sigmaSample A ω) m) ω)) := by
      intro s hs
      have heq : (fun ω ↦ lyapunovFun γ (sampledChain n (truncIdx (sigmaSample A ω) m) ω)) ⁻¹' s =
          ⋃ k ∈ Finset.range (m + 1),
            {ω | truncIdx (sigmaSample A ω) m = k} ∩
              {ω | lyapunovFun γ (sampledChain n k ω) ∈ s} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Finset.mem_range]
        exact ⟨fun h ↦ ⟨truncIdx (sigmaSample A ω) m, Nat.lt_succ_of_le (truncIdx_le _ m), rfl, h⟩,
          fun ⟨k, _, hk, h⟩ ↦ hk ▸ h⟩
      rw [heq]
      exact Finset.measurableSet_biUnion _ fun k _ ↦
        (((measurable_of_countable (fun s ↦ truncIdx s m)).comp (measurable_sigmaSample A))
          (measurableSet_singleton k)).inter
          (((measurable_of_countable (lyapunovFun γ)).comp (measurable_sampledChain' n k)) hs)
    refine hdom_int.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (lyapunovFun_nonneg γ _)]
    exact Finset.single_le_sum (f := fun k ↦ lyapunovFun γ (sampledChain n k ω))
      (fun k _ ↦ lyapunovFun_nonneg γ _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (truncIdx_le (sigmaSample A ω) m)))
  have hτ_trunc_int : ∀ m, Integrable (fun ω ↦
      ((WithTop.untopD 0 (tauSeq n (truncIdx (sigmaSample A ω) m) ω) : ℕ) : ℝ)) P := fun m ↦ by
    have htele_eq : (fun ω : ℕ → FullState n ↦
        ((WithTop.untopD 0 (tauSeq n (truncIdx (sigmaSample A ω) m) ω) : ℕ) : ℝ)) =
        fun ω ↦ ((WithTop.untopD 0 (tau0 n ω) : ℕ) : ℝ) + ∑ k ∈ Finset.range m,
          (((WithTop.untopD 0 (tauSeq n (k + 1) ω) : ℕ) : ℝ) -
            ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ)) * indσ k ω := by
      ext ω
      rw [sum_range_sub_indicator_lt (fun k ↦ ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ))
        (sigmaSample A ω) m, tauSeq_zero]
      ring
    rw [htele_eq]
    exact (hτ0_int α).add (MeasureTheory.integrable_finsetSum _ fun k _ ↦ hrhs_int k)
  have hsum_lhs : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, ∫ ω, (lyapunovFun γ (sampledChain n (k + 1) ω) -
          lyapunovFun γ (sampledChain n k ω)) * indσ k ω ∂P =
        ∫ ω, lyapunovFun γ (sampledChain n (truncIdx (sigmaSample A ω) m) ω) ∂P - L0 := fun m ↦ by
    rw [← MeasureTheory.integral_finsetSum _ fun k _ ↦ hlhs_int k]
    have hfn : (fun ω ↦ ∑ k ∈ Finset.range m,
        (lyapunovFun γ (sampledChain n (k + 1) ω) -
          lyapunovFun γ (sampledChain n k ω)) * indσ k ω) =
        fun ω ↦ lyapunovFun γ (sampledChain n (truncIdx (sigmaSample A ω) m) ω) -
          lyapunovFun γ (sampledChain n 0 ω) := by
      ext ω
      exact sum_range_sub_indicator_lt (fun k ↦ lyapunovFun γ (sampledChain n k ω))
        (sigmaSample A ω) m
    rw [hfn, integral_sub (hLY_trunc_int m) (hLY_int α 0)]
  have hsum_prob : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, P.real {ω | (k : WithTop ℕ) < sigmaSample A ω} ≤ L0 / ε := fun m ↦ by
    have hsum_rhs : ∑ k ∈ Finset.range m, ∫ ω, indσ k ω ∂P =
        ∑ k ∈ Finset.range m, P.real {ω | (k : WithTop ℕ) < sigmaSample A ω} := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [indσ]
      rw [show (fun ω : ℕ → FullState n ↦
            if (k : WithTop ℕ) < sigmaSample A ω then (1 : ℝ) else 0) =
          {ω | (k : WithTop ℕ) < sigmaSample A ω}.indicator (fun _ ↦ (1 : ℝ)) from
            by ext ω; simp [Set.indicator],
        integral_indicator (measurableSet_lt_sigmaSample A k), setIntegral_const, smul_eq_mul,
        mul_one]
    have hle_sum : ∑ k ∈ Finset.range m, ∫ ω, (lyapunovFun γ (sampledChain n (k + 1) ω) -
          lyapunovFun γ (sampledChain n k ω)) * indσ k ω ∂P ≤
        -ε * ∑ k ∈ Finset.range m, ∫ ω, indσ k ω ∂P := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ hexp_prob k
    rw [hsum_lhs m, hsum_rhs] at hle_sum
    have hL_nn : 0 ≤ ∫ ω, lyapunovFun γ (sampledChain n (truncIdx (sigmaSample A ω) m) ω) ∂P :=
      integral_nonneg fun _ ↦ lyapunovFun_nonneg γ _
    exact (le_div_iff₀ hε).mpr (by linarith)
  have hσ_lint_le : ∫⁻ ω, toENNRealWt (sigmaSample A ω) ∂P ≤ ENNReal.ofReal (L0 / ε) := by
    rw [lintegral_toENNRealWt_eq_tsum_lt, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun m ↦ ?_
    have hm_eq : ∑ k ∈ Finset.range m, P {ω | (k : WithTop ℕ) < sigmaSample A ω} =
        ENNReal.ofReal (∑ k ∈ Finset.range m, P.real {ω | (k : WithTop ℕ) < sigmaSample A ω}) := by
      have hreal_eq : ∀ k : ℕ, P {ω | (k : WithTop ℕ) < sigmaSample A ω} =
          ENNReal.ofReal (P.real {ω | (k : WithTop ℕ) < sigmaSample A ω}) := fun k ↦ by
        rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
      simp_rw [hreal_eq]
      exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by
        rw [Measure.real_def]; exact ENNReal.toReal_nonneg).symm
    rw [hm_eq]
    exact ENNReal.ofReal_le_ofReal (hsum_prob m)
  have hσ_ae : ∀ᵐ ω ∂P, sigmaSample A ω ≠ ⊤ := by
    have hlt := MeasureTheory.ae_lt_top
      ((measurable_of_countable toENNRealWt).comp (measurable_sigmaSample A))
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hσ_lint_le)
    filter_upwards [hlt] with ω hω htop
    dsimp only [Function.comp_def] at hω
    rw [htop, toENNRealWt_top] at hω
    exact lt_irrefl ∞ hω
  have hτ_trunc_le : ∀ m : ℕ,
      ∫ ω, ((WithTop.untopD 0 (tauSeq n (truncIdx (sigmaSample A ω) m) ω) : ℕ) : ℝ) ∂P ≤
        T0 + L0 / ε := fun m ↦ by
    have hsum_rhs : ∑ k ∈ Finset.range m, ∫ ω, (((WithTop.untopD 0 (tauSeq n (k + 1) ω) : ℕ) : ℝ) -
          ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ)) * indσ k ω ∂P =
        ∫ ω, ((WithTop.untopD 0 (tauSeq n (truncIdx (sigmaSample A ω) m) ω) : ℕ) : ℝ) ∂P - T0 := by
      rw [← MeasureTheory.integral_finsetSum _ fun k _ ↦ hrhs_int k]
      have hfn : (fun ω ↦ ∑ k ∈ Finset.range m,
          (((WithTop.untopD 0 (tauSeq n (k + 1) ω) : ℕ) : ℝ) -
            ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ)) * indσ k ω) =
          fun ω ↦ ((WithTop.untopD 0 (tauSeq n (truncIdx (sigmaSample A ω) m) ω) : ℕ) : ℝ) -
            ((WithTop.untopD 0 (tau0 n ω) : ℕ) : ℝ) := by
        ext ω
        rw [sum_range_sub_indicator_lt (fun k ↦ ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ))
          (sigmaSample A ω) m, tauSeq_zero]
      rw [hfn, integral_sub (hτ_trunc_int m) (hτ0_int α)]
    have hle_sum : ∑ k ∈ Finset.range m, ∫ ω, (lyapunovFun γ (sampledChain n (k + 1) ω) -
          lyapunovFun γ (sampledChain n k ω)) * indσ k ω ∂P ≤
        -ε * ∑ k ∈ Finset.range m, ∫ ω, (((WithTop.untopD 0 (tauSeq n (k + 1) ω) : ℕ) : ℝ) -
          ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ)) * indσ k ω ∂P := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ hexp_drift k
    rw [hsum_lhs m, hsum_rhs] at hle_sum
    have hL_nn : 0 ≤ ∫ ω, lyapunovFun γ (sampledChain n (truncIdx (sigmaSample A ω) m) ω) ∂P :=
      integral_nonneg fun _ ↦ lyapunovFun_nonneg γ _
    have hsub_le :
        ∫ ω, ((WithTop.untopD 0 (tauSeq n (truncIdx (sigmaSample A ω) m) ω) : ℕ) : ℝ) ∂P - T0 ≤
          L0 / ε := (le_div_iff₀ hε).mpr (by linarith)
    linarith
  have hτ_all_ae : ∀ᵐ ω ∂P, ∀ k : ℕ, tauSeq n k ω ≠ ⊤ := ae_all_iff.mpr fun k ↦ hτ_ae α k
  let g : ℕ → (ℕ → FullState n) → ℝ≥0∞ := fun m ω ↦
    toENNRealWt (tauSeq n (truncIdx (sigmaSample A ω) m) ω)
  have hg_meas : ∀ m, Measurable (g m) := fun m s hs ↦ by
    have heq : g m ⁻¹' s = ⋃ k ∈ Finset.range (m + 1),
        {ω | truncIdx (sigmaSample A ω) m = k} ∩
          {ω | toENNRealWt (tauSeq n k ω) ∈ s} := by
      ext ω
      simp only [g, Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Finset.mem_range]
      exact ⟨fun h ↦ ⟨truncIdx (sigmaSample A ω) m, Nat.lt_succ_of_le (truncIdx_le _ m), rfl, h⟩,
        fun ⟨k, _, hk, h⟩ ↦ hk ▸ h⟩
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun k _ ↦
      (((measurable_of_countable (fun s ↦ truncIdx s m)).comp (measurable_sigmaSample A))
        (measurableSet_singleton k)).inter
        (((measurable_of_countable toENNRealWt).comp
          ((isStoppingTime_tauSeq n k).measurable.mono
            (isStoppingTime_tauSeq n k).measurableSpace_le le_rfl)) hs)
  have hg_mono : Monotone g := fun m₁ m₂ hm ω ↦
    toENNRealWt_mono (tauSeq_mono (truncIdx_mono (sigmaSample A ω) hm) ω)
  have hτSigma_le_iSup :
      ∀ᵐ ω ∂P, toENNRealWt (tauSigma A ω) ≤ ⨆ m, g m ω := by
    filter_upwards [hσ_ae, hτ_all_ae] with ω hσ hτ
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hσ
    rw [tauSigma_coe hs.symm]
    refine le_iSup_of_le s ?_
    have hidx : truncIdx (sigmaSample A ω) s = s := by
      rw [← hs]
      simp [truncIdx]
    dsimp only [g]
    rw [hidx]
  have hg_lint : ∀ m : ℕ, ∫⁻ ω, g m ω ∂P ≤ ENNReal.ofReal (T0 + L0 / ε) := fun m ↦ by
    have hcongr : g m =ᵐ[P] fun ω ↦ ENNReal.ofReal
        ((WithTop.untopD 0 (tauSeq n (truncIdx (sigmaSample A ω) m) ω) : ℕ) : ℝ) := by
      filter_upwards [hτ_all_ae] with ω hτ
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (hτ (truncIdx (sigmaSample A ω) m))
      dsimp only [g]
      rw [← ht, toENNRealWt_some, WithTop.untopD_coe, ENNReal.ofReal_natCast]
    rw [lintegral_congr_ae hcongr, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (hτ_trunc_int m) (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hτ_trunc_le m)
  have hτSigma_lint : ∫⁻ ω, toENNRealWt (tauSigma A ω) ∂P ≤ ENNReal.ofReal (T0 + L0 / ε) := by
    calc
      ∫⁻ ω, toENNRealWt (tauSigma A ω) ∂P
          ≤ ∫⁻ ω, ⨆ m, g m ω ∂P := lintegral_mono_ae hτSigma_le_iSup
      _ = ⨆ m, ∫⁻ ω, g m ω ∂P := MeasureTheory.lintegral_iSup hg_meas hg_mono
      _ ≤ ENNReal.ofReal (T0 + L0 / ε) := iSup_le hg_lint
  have hτA_lint : ∫⁻ ω, toENNRealWt (tauA A ω) ∂P < ⊤ := by
    have hle_ae : (fun ω ↦ toENNRealWt (tauA A ω)) ≤ᵐ[P] fun ω ↦ toENNRealWt (tauSigma A ω) := by
      filter_upwards [hσ_ae, hτ_all_ae] with ω hσ hτ
      exact toENNRealWt_mono (tauA_le_tauSigma_of_ne_top hσ hτ)
    exact lt_of_le_of_lt ((lintegral_mono_ae hle_ae).trans hτSigma_lint) ENNReal.ofReal_lt_top
  rw [ProbabilityTheory.Kernel.meanSetReturnTime_def]
  have hmc_eq : TauCeti.Probability.markovChainLaw (Measure.dirac a) κ_sub =
      TauCeti.Probability.markovChainLaw (Measure.dirac a)
        (κ.subtype (measurableSet_reachableSet κ)) := by
    have hcongr : ∀ (k₁ k₂ : Kernel (reachableSet κ) (reachableSet κ))
        [h₁ : IsMarkovKernel k₁] [h₂ : IsMarkovKernel k₂], k₁ = k₂ →
        TauCeti.Probability.markovChainLaw (Measure.dirac a) k₁ =
          TauCeti.Probability.markovChainLaw (Measure.dirac a) k₂ := by
      rintro k₁ _ h₁ h₂ rfl
      have hinst : h₁ = h₂ := by
        rcases h₁ with ⟨p₁⟩; rcases h₂ with ⟨p₂⟩; congr
      rw [hinst]
    exact hcongr _ _ hκ_sub
  rw [hmc_eq]
  have hsub := ProbabilityTheory.Kernel.lintegral_hittingAfter_markovChainLaw_subtype κ
    (measurableSet_reachableSet κ) (Measure.dirac a) (Set.to_countable A).measurableSet 1
  simp only [Measure.map_dirac] at hsub
  have heq_sub :
      ∫⁻ (ω : ℕ → reachableSet κ),
          ENat.toENNReal (hittingAfter (fun k ω ↦ ω k) (Subtype.val ⁻¹' A) 1 ω)
          ∂TauCeti.Probability.markovChainLaw (Measure.dirac a)
            (κ.subtype (measurableSet_reachableSet κ)) =
        ∫⁻ (ω : ℕ → FullState n),
          toENNRealWt (hittingAfter (fun k ω ↦ ω k) A 1 ω)
          ∂TauCeti.Probability.markovChainLaw (Measure.dirac a.1) κ := by
    have h1 :
        ∫⁻ (ω : ℕ → reachableSet κ),
            ENat.toENNReal (hittingAfter (fun k ω ↦ ω k) (Subtype.val ⁻¹' A) 1 ω)
            ∂TauCeti.Probability.markovChainLaw (Measure.dirac a)
              (κ.subtype (measurableSet_reachableSet κ)) =
          ∫⁻ (ω : ℕ → reachableSet κ),
            (hittingAfter (fun k ω ↦ ω k) (Subtype.val ⁻¹' A) 1 ω).recTopCoe ⊤
              (fun k ↦ (k : ℝ≥0∞))
            ∂TauCeti.Probability.markovChainLaw (Measure.dirac a)
              (κ.subtype (measurableSet_reachableSet κ)) :=
      lintegral_congr fun ω ↦ by
        cases hittingAfter (fun k ω ↦ ω k) (Subtype.val ⁻¹' A) 1 ω <;> rfl
    have h2 :
        ∫⁻ (ω : ℕ → FullState n),
            (hittingAfter (fun k ω ↦ ω k) A 1 ω).recTopCoe ⊤ (fun k ↦ (k : ℝ≥0∞))
            ∂TauCeti.Probability.markovChainLaw (Measure.dirac a.1) κ =
          ∫⁻ (ω : ℕ → FullState n),
            toENNRealWt (hittingAfter (fun k ω ↦ ω k) A 1 ω)
            ∂TauCeti.Probability.markovChainLaw (Measure.dirac a.1) κ :=
      lintegral_congr fun ω ↦ by
        cases hittingAfter (fun k ω ↦ ω k) A 1 ω <;> rfl
    exact h1.trans (hsub.trans h2)
  rw [heq_sub]
  simpa only [tauA_def, P] using hτA_lint

/-! ### Stability of PI in the $n = 1$ single-server case -/

/-- Stability of the restricted PI Markov chain when $n = 1$ via Foster's linear Lyapunov
criterion (`V α = α₁`). -/
theorem pi_stability_one {n smax : ℕ} (hn : n = 1)
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ)) νA)
    (hsub : lam νA < ∑ i : Fin n, mu νS i) :
    (∀ α : PIState νA νS, (piKernel νA νS).IsPositiveRecurrent α) ∧
      (∃! π : Measure (PIState νA νS), IsProbabilityMeasure π ∧ (piKernel νA νS).Invariant π) ∧
      (∀ (π : Measure (PIState νA νS)), IsProbabilityMeasure π → (piKernel νA νS).Invariant π →
        ∀ (α : PIState νA νS) (B : Set (PIState νA νS)),
          Filter.Tendsto (fun t : ℕ ↦ ((piKernel νA νS) ^ t) α B) Filter.atTop (nhds (π B))) := by
  subst hn
  have hsmax : 1 ≤ smax := by
    obtain ⟨s₀, hs₀⟩ := (hS_supp 0).exists
    exact hs₀.1.trans hs₀.2
  have hirr : (piKernel νA νS).IsIrreducible Measure.count :=
    isIrreducible_piKernel νA νS hA_zero hS_supp
  have haper : (piKernel νA νS).IsAperiodic := isAperiodic_piKernel νA νS hA_zero hS_supp
  let A : Set (PIState νA νS) := {x | x.1.1 0 < smax}
  have hA_fin : A.Finite := by
    have hsub_full : Subtype.val '' A ⊆
        (Set.pi Set.univ fun _ : Fin 1 ↦ (Finset.range smax : Set ℕ)) ×ˢ
          (Set.univ : Set (Fin 1)) := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨fun i _ ↦ ?_, Set.mem_univ _⟩
      rw [Fin.eq_zero i]
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr hx)
    have himg : (Subtype.val '' A).Finite :=
      ((Set.Finite.pi fun _ ↦ (Finset.range smax).finite_toSet).prod Set.finite_univ).subset
        hsub_full
    exact himg.of_finite_image Subtype.coe_injective.injOn
  have hA_ne : A.Nonempty :=
    ⟨⟨emptyState 0, emptyState_mem_reachableSet hA_zero hS_supp 0⟩,
      by simpa [A] using Nat.succ_le_iff.mp hsmax⟩
  let ε : ℝ := mu νS 0 - lam νA
  have hε : 0 < ε := by
    rw [Fin.sum_univ_one] at hsub
    exact sub_pos.mpr hsub
  let V_full : FullState 1 → ℝ := fun α ↦ (α.1 0 : ℝ)
  let V : PIState νA νS → ℝ := fun x ↦ V_full x.1
  have hV_nn : ∀ x : PIState νA νS, 0 ≤ V x := fun _ ↦ Nat.cast_nonneg _
  have hint_full : ∀ α : FullState 1,
      Integrable V_full (piFullKernel νA νS α) ∧
      ∫ β, V_full β ∂(piFullKernel νA νS α) =
        ∫ q : ℕ × (Fin 1 → ℕ), ((α.1 0 + q.1 - q.2 0 : ℕ) : ℝ) ∂(slotNoiseMeasure νA νS) :=
    fun α ↦ by
      let g_noise : ℕ × (Fin 1 → ℕ) → ℝ := fun q ↦ ((α.1 0 + q.1 - q.2 0 : ℕ) : ℝ)
      have hg_int : Integrable g_noise (slotNoiseMeasure νA νS) := by
        have hdom : Integrable (fun q : ℕ × (Fin 1 → ℕ) ↦ (α.1 0 : ℝ) + (q.1 : ℝ))
            (slotNoiseMeasure νA νS) := by
          have hf1 : MeasurePreserving (fun q : ℕ × (Fin 1 → ℕ) ↦ q.1)
              (slotNoiseMeasure νA νS) νA := by
            rw [slotNoiseMeasure_def]; exact MeasureTheory.measurePreserving_fst
          exact (integrable_const _).add (hf1.integrable_comp_of_integrable hA_int)
        refine hdom.mono' (measurable_of_countable g_noise).aestronglyMeasurable ?_
        filter_upwards with q
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (Nat.sub_le (α.1 0 + q.1) (q.2 0))
      have hmp : MeasurePreserving (fun p : Fin 1 × (ℕ × (Fin 1 → ℕ)) ↦ p.2)
          ((liKernel α).prod (slotNoiseMeasure νA νS)) (slotNoiseMeasure νA νS) :=
        MeasureTheory.measurePreserving_snd
      have hcomp_eq : (fun p : Fin 1 × (ℕ × (Fin 1 → ℕ)) ↦ V_full (piStep α.1 p.1 p.2.1 p.2.2)) =
          fun p ↦ g_noise p.2 := by
        ext p
        simp [V_full, g_noise, fst_piStep, Subsingleton.elim p.1 0]
      have hp_int : Integrable (fun p : Fin 1 × (ℕ × (Fin 1 → ℕ)) ↦
          V_full (piStep α.1 p.1 p.2.1 p.2.2)) ((liKernel α).prod (slotNoiseMeasure νA νS)) := by
        rw [hcomp_eq]
        exact hmp.integrable_comp_of_integrable hg_int
      have hmap_int : Integrable V_full (piFullKernel νA νS α) := by
        rw [piFullKernel_apply]
        exact (integrable_map_measure (measurable_of_countable V_full).aestronglyMeasurable
          (measurable_of_countable _).aemeasurable).mpr hp_int
      refine ⟨hmap_int, ?_⟩
      rw [piFullKernel_apply,
        integral_map (measurable_of_countable _).aemeasurable
          (measurable_of_countable V_full).aestronglyMeasurable,
        hcomp_eq, ← integral_map hmp.measurable.aemeasurable
          (measurable_of_countable g_noise).aestronglyMeasurable, hmp.map_eq]
  have hsub_law : ∀ x : PIState νA νS,
      (piKernel νA νS x).map Subtype.val = piFullKernel νA νS x.1 := fun x ↦ by
    have hmap := Kernel.map_subtype (piFullKernel νA νS) (measurableSet_reachableSet _)
      (reachableSet_isClosedSet _)
    have hx := congrArg (fun k : Kernel (PIState νA νS) (FullState 1) ↦ k x) hmap
    simpa only [Kernel.map_apply _ measurable_subtype_coe, Kernel.comap_apply, piKernel_def]
      using hx
  have hsumm : ∀ x : PIState νA νS,
      Summable (fun y : PIState νA νS ↦ (piKernel νA νS x).real {y} * V y) ∧
      ∑' y : PIState νA νS, (piKernel νA νS x).real {y} * V y =
        ∫ q : ℕ × (Fin 1 → ℕ), ((x.1.1 0 + q.1 - q.2 0 : ℕ) : ℝ) ∂(slotNoiseMeasure νA νS) :=
    fun x ↦ by
      have hint_x : Integrable V (piKernel νA νS x) := by
        change Integrable (V_full ∘ Subtype.val) (piKernel νA νS x)
        rw [← integrable_map_measure (measurable_of_countable V_full).aestronglyMeasurable
          measurable_subtype_coe.aemeasurable, hsub_law x]
        exact (hint_full x.1).1
      have hlint : ∑' y : PIState νA νS, ENNReal.ofReal (V y) * (piKernel νA νS x) {y} =
          ENNReal.ofReal (∫ y, V y ∂(piKernel νA νS x)) := by
        rw [← lintegral_countable' (fun y ↦ ENNReal.ofReal (V y)),
          ofReal_integral_eq_lintegral_ofReal hint_x (ae_of_all _ hV_nn)]
      have hsum : Summable (fun y : PIState νA νS ↦ (piKernel νA νS x).real {y} * V y) := by
        have hs0 := ENNReal.summable_toReal (hlint ▸ ENNReal.ofReal_ne_top)
        refine hs0.congr fun y ↦ ?_
        rw [ENNReal.toReal_mul, Measure.real_def, ENNReal.toReal_ofReal (hV_nn y), mul_comm]
      have htsum_eq : ∑' y : PIState νA νS, (piKernel νA νS x).real {y} * V y =
          ∫ y, V y ∂(piKernel νA νS x) := by
        simpa only [smul_eq_mul] using (MeasureTheory.integral_countable hint_x).symm
      have hint_eq : ∫ y, V y ∂(piKernel νA νS x) =
          ∫ q : ℕ × (Fin 1 → ℕ), ((x.1.1 0 + q.1 - q.2 0 : ℕ) : ℝ) ∂(slotNoiseMeasure νA νS) := by
        calc
          ∫ y, V y ∂(piKernel νA νS x)
              = ∫ β, V_full β ∂((piKernel νA νS x).map Subtype.val) :=
            (integral_map measurable_subtype_coe.aemeasurable
              (measurable_of_countable V_full).aestronglyMeasurable).symm
          _ = ∫ β, V_full β ∂(piFullKernel νA νS x.1) := by rw [hsub_law x]
          _ = _ := (hint_full x.1).2
      exact ⟨hsum, htsum_eq.trans hint_eq⟩
  have hdrift : ∀ x ∉ A,
      Summable (fun y : PIState νA νS ↦ (piKernel νA νS x).real {y} * V y) ∧
      ε + ∑' y : PIState νA νS, (piKernel νA νS x).real {y} * V y ≤ V x := fun x hx ↦ by
    have hsmax_le : smax ≤ x.1.1 0 := by simpa [A] using hx
    have hf1 : MeasurePreserving (fun q : ℕ × (Fin 1 → ℕ) ↦ q.1)
        (slotNoiseMeasure νA νS) νA := by
      rw [slotNoiseMeasure_def]; exact MeasureTheory.measurePreserving_fst
    have hf2 : MeasurePreserving (fun q : ℕ × (Fin 1 → ℕ) ↦ q.2 0)
        (slotNoiseMeasure νA νS) (νS 0) := by
      have hm2 : MeasurePreserving (fun q : ℕ × (Fin 1 → ℕ) ↦ q.2)
          (slotNoiseMeasure νA νS) (Measure.pi νS) := by
        rw [slotNoiseMeasure_def]; exact MeasureTheory.measurePreserving_snd
      exact (measurePreserving_eval νS 0).comp hm2
    have hae_s : ∀ᵐ q : ℕ × (Fin 1 → ℕ) ∂(slotNoiseMeasure νA νS), q.2 0 ≤ x.1.1 0 + q.1 := by
      filter_upwards [hf2.quasiMeasurePreserving.ae (hS_supp 0)] with q hq
      omega
    have heq_int : ∫ q : ℕ × (Fin 1 → ℕ), ((x.1.1 0 + q.1 - q.2 0 : ℕ) : ℝ)
          ∂(slotNoiseMeasure νA νS) =
        V x - ε := by
      have hae_fn : (fun q : ℕ × (Fin 1 → ℕ) ↦ ((x.1.1 0 + q.1 - q.2 0 : ℕ) : ℝ)) =ᵐ[
          slotNoiseMeasure νA νS] fun q ↦ (x.1.1 0 : ℝ) + (q.1 : ℝ) - (q.2 0 : ℝ) := by
        filter_upwards [hae_s] with q hq
        rw [Nat.cast_sub hq, Nat.cast_add]
      have hconst_int : Integrable (fun _ : ℕ × (Fin 1 → ℕ) ↦ (x.1.1 0 : ℝ))
          (slotNoiseMeasure νA νS) := integrable_const _
      have ha_int : Integrable (fun q : ℕ × (Fin 1 → ℕ) ↦ (q.1 : ℝ)) (slotNoiseMeasure νA νS) :=
        hf1.integrable_comp_of_integrable hA_int
      have hab_int : Integrable (fun q : ℕ × (Fin 1 → ℕ) ↦ (x.1.1 0 : ℝ) + (q.1 : ℝ))
          (slotNoiseMeasure νA νS) := hconst_int.add ha_int
      have hs_int : Integrable (fun q : ℕ × (Fin 1 → ℕ) ↦ (q.2 0 : ℝ))
          (slotNoiseMeasure νA νS) :=
        hf2.integrable_comp_of_integrable (integrable_service νS hS_supp 0)
      have h_q1 : ∫ q : ℕ × (Fin 1 → ℕ), (q.1 : ℝ) ∂(slotNoiseMeasure νA νS) = lam νA := by
        rw [← integral_map hf1.measurable.aemeasurable
          (measurable_of_countable (fun a : ℕ ↦ (a : ℝ))).aestronglyMeasurable,
          hf1.map_eq, lam_def]
      have h_q2 : ∫ q : ℕ × (Fin 1 → ℕ), (q.2 0 : ℝ) ∂(slotNoiseMeasure νA νS) = mu νS 0 := by
        rw [← integral_map hf2.measurable.aemeasurable
          (measurable_of_countable (fun s : ℕ ↦ (s : ℝ))).aestronglyMeasurable,
          hf2.map_eq, mu_def]
      rw [integral_congr_ae hae_fn, integral_sub hab_int hs_int,
        integral_add hconst_int ha_int, integral_const, smul_eq_mul, Measure.real_def,
        measure_univ, ENNReal.toReal_one, one_mul, h_q1, h_q2]
      dsimp only [V, V_full, ε]
      ring
    refine ⟨(hsumm x).1, ?_⟩
    rw [(hsumm x).2, heq_int]
    linarith
  have hbound : ∀ a ∈ A, Summable (fun y : PIState νA νS ↦ (piKernel νA νS a).real {y} * V y) :=
    fun a _ ↦ (hsumm a).1
  refine ⟨fun α ↦ Kernel.isPositiveRecurrent_of_foster_real (piKernel νA νS)
      A hA_fin hA_ne ε hε V hV_nn hdrift hbound α, ?_, fun π _ hπ α B ↦
      tendsto_pow_apply_of_invariant (piKernel νA νS) haper hπ α B⟩
  exact Kernel.existsUnique_invariant_probabilityMeasure_of_foster_real (piKernel νA νS)
    A hA_fin hA_ne ε hε V hV_nn hdrift hbound

/-! ### Stability of PI for $n \ge 2$ and full Theorem 3.2 -/

private theorem pi_stability_two_le {n smax : ℕ} (hn : 2 ≤ n)
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) νA)
    (hsub : lam νA < ∑ i : Fin n, mu νS i) :
    (∀ α : PIState νA νS, (piKernel νA νS).IsPositiveRecurrent α) ∧
      (∃! π : Measure (PIState νA νS), IsProbabilityMeasure π ∧ (piKernel νA νS).Invariant π) ∧
      (∀ (π : Measure (PIState νA νS)), IsProbabilityMeasure π → (piKernel νA νS).Invariant π →
        ∀ (α : PIState νA νS) (B : Set (PIState νA νS)),
          Filter.Tendsto (fun t : ℕ ↦ ((piKernel νA νS) ^ t) α B) Filter.atTop (nhds (π B))) := by
  have : NeZero n := ⟨by omega⟩
  have hsmax : 1 ≤ smax := by
    obtain ⟨s₀, hs₀⟩ := (hS_supp 0).exists
    exact hs₀.1.trans hs₀.2
  obtain ⟨γ, ε, A, hγ0, hγ1, hε, hA_fin, hA_ne, hA_sub, hdrift⟩ :=
    pi_lem_drift hn hsmax νA νS hA_zero hS_supp hA_int hsub
  let A_sub : Set (PIState νA νS) := Subtype.val ⁻¹' A
  have hA_sub_fin : A_sub.Finite := hA_fin.preimage Subtype.coe_injective.injOn
  have hA_sub_ne : A_sub.Nonempty := let ⟨x, hx⟩ := hA_ne; ⟨⟨x, hA_sub hx⟩, hx⟩
  have hτ_ae : ∀ (α : FullState n) (k : ℕ),
      ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α) (piFullKernel νA νS)),
        tauSeq n k ω ≠ ⊤ := fun α k ↦ by
    rw [← piPathLaw_def]
    filter_upwards [ae_isValidPIPath_piPathLaw νA νS hS_supp α] with ω hω
    exact tauSeq_ne_top_of_isValidPIPath hn hω k
  have hτ_lt : ∀ (α : FullState n) (k : ℕ),
      ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α) (piFullKernel νA νS)),
        WithTop.untopD 0 (tauSeq n k ω) < WithTop.untopD 0 (tauSeq n (k + 1) ω) := fun α k ↦ by
    rw [← piPathLaw_def]
    filter_upwards [ae_isValidPIPath_piPathLaw νA νS hS_supp α] with ω hω
    exact untopD_tauSeq_lt_succ_of_isValidPIPath hn hω k
  have hLY_int : ∀ (α : FullState n) (k : ℕ),
      Integrable (fun ω : ℕ → FullState n ↦ lyapunovFun γ (sampledChain n k ω))
        (TauCeti.Probability.markovChainLaw (Measure.dirac α) (piFullKernel νA νS)) := fun α k ↦ by
    rw [← piPathLaw_def]
    exact integrable_lyapunovFun_sampledChain_of_sq hγ0 hγ1
      (piPathLaw_sampledChain_second_moment_le hn νA νS hS_supp hA_int α k).1
  have hτ0_int : ∀ (α : FullState n),
      Integrable (fun ω : ℕ → FullState n ↦ ((WithTop.untopD 0 (tau0 n ω) : ℕ) : ℝ))
        (TauCeti.Probability.markovChainLaw (Measure.dirac α) (piFullKernel νA νS)) := fun α ↦ by
    have hae_valid : ∀ᵐ ω ∂(piPathLaw νA νS α), IsValidPIPath smax ω :=
      ae_isValidPIPath_piPathLaw νA νS hS_supp α
    have h0_ae : ∀ᵐ ω ∂(piPathLaw νA νS α), ω 0 = α := by
      simpa [piPathLaw_def] using
        TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (piFullKernel νA νS) α
    rw [← piPathLaw_def]
    refine (integrable_const (max (maxQueue α.1) 1 : ℝ)).mono'
      (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        ((measurable_of_countable (WithTop.untopD (0 : ℕ))).comp
          ((isStoppingTime_tau0 n).measurable.mono
            (isStoppingTime_tau0 n).measurableSpace_le le_rfl))).aestronglyMeasurable) ?_
    filter_upwards [hae_valid, h0_ae] with ω hω hω0
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h1 := untopD_tau0_le_max_maxQueue_of_isValidPIPath hn hω
    rw [hω0] at h1
    exact_mod_cast h1
  have hΔ_int : ∀ (α : FullState n) (k : ℕ),
      Integrable (fun ω : ℕ → FullState n ↦
          ((WithTop.untopD 0 (tauSeq n (k + 1) ω) : ℕ) : ℝ) -
            ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ))
        (TauCeti.Probability.markovChainLaw (Measure.dirac α) (piFullKernel νA νS)) := fun α k ↦
    integrable_tauSeq_sub_of_step (piFullKernel νA νS) α (C_τ := 1)
      (fun β ↦ by simpa only [tauSeq_zero] using hτ_ae β 0) (hτ_ae α)
      (fun β ↦ by
        refine ⟨hτ0_int β, ?_⟩
        rw [one_mul, ← piPathLaw_def]
        have hae_valid := ae_isValidPIPath_piPathLaw νA νS hS_supp β
        have h0_ae : ∀ᵐ ω ∂(piPathLaw νA νS β), ω 0 = β := by
          simpa [piPathLaw_def] using
            TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (piFullKernel νA νS) β
        have hle_ae : ∀ᵐ ω ∂(piPathLaw νA νS β),
            ((WithTop.untopD 0 (tau0 n ω) : ℕ) : ℝ) ≤ (max (maxQueue β.1) 1 : ℝ) := by
          filter_upwards [hae_valid, h0_ae] with ω hω hω0
          have h1 := untopD_tau0_le_max_maxQueue_of_isValidPIPath hn hω
          rw [hω0] at h1
          exact_mod_cast h1
        have hmono := integral_mono_ae (by rw [piPathLaw_def]; exact hτ0_int β)
          (integrable_const _) hle_ae
        simp only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
          one_mul] at hmono
        have hM1 : (1 : ℝ) ≤ (max (maxQueue β.1) 1 : ℝ) := by
          exact_mod_cast le_max_right (maxQueue β.1) 1
        exact hmono.trans (by nlinarith))
      k (by rw [← piPathLaw_def]; exact (piPathLaw_sampledChain_second_moment_le hn νA νS hS_supp
        hA_int α k).1)
  have hret : ∀ a ∈ A_sub, (piKernel νA νS).meanSetReturnTime A_sub a < ⊤ :=
    meanSetReturnTime_lt_top_of_sampled_drift (piFullKernel νA νS) (piKernel νA νS)
      (piKernel_def νA νS) A hε hτ_ae hτ_lt hLY_int hΔ_int hτ0_int
      (fun k α hα ↦ by simpa [piPathLaw_def] using hdrift k hα)
  have hirr : (piKernel νA νS).IsIrreducible Measure.count :=
    isIrreducible_piKernel νA νS hA_zero hS_supp
  have haper : (piKernel νA νS).IsAperiodic := isAperiodic_piKernel νA νS hA_zero hS_supp
  refine ⟨fun α ↦ Kernel.isPositiveRecurrent_of_meanSetReturnTime_lt_top (piKernel νA νS)
      A_sub hA_sub_fin hA_sub_ne hret α, ?_, fun π _ hπ α B ↦
      Kernel.tendsto_pow_apply_of_meanSetReturnTime_lt_top (piKernel νA νS) haper
        A_sub hA_sub_fin hA_sub_ne hret hπ α (Set.to_countable B).measurableSet⟩
  exact Kernel.existsUnique_invariant_probabilityMeasure_of_meanSetReturnTime_lt_top
    (piKernel νA νS) A_sub hA_sub_fin hA_sub_ne hret

/-- **Theorem 3.2**: under the subcriticality condition $\lambda < \sum_{i=1}^n \mu_i$
(with $\mathbb{P}(a(1) = 0) > 0$, $\mathbb{E}[a(1)^2] < \infty$, and
$1 \le s_i(1) \le s_{\max}$ a.s.), the PI Markov chain on $\mathcal{A}$ is (i) positive
recurrent, (ii) has a unique stationary distribution $\pi_X$, and (iii) satisfies
$\mathbb{P}_\alpha(X(t) \in B) \to \pi_X(B)$ as $t \to \infty$ for every $\alpha \in \mathcal{A}$
and $B \subseteq \mathcal{A}$. -/
theorem pi_stability_theorem {n smax : ℕ} [NeZero n]
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) νA)
    (hsub : lam νA < ∑ i : Fin n, mu νS i) :
    (∀ α : PIState νA νS, (piKernel νA νS).IsPositiveRecurrent α) ∧
      (∃! π : Measure (PIState νA νS), IsProbabilityMeasure π ∧ (piKernel νA νS).Invariant π) ∧
      (∀ (π : Measure (PIState νA νS)), IsProbabilityMeasure π → (piKernel νA νS).Invariant π →
        ∀ (α : PIState νA νS) (B : Set (PIState νA νS)),
          Filter.Tendsto (fun t : ℕ ↦ ((piKernel νA νS) ^ t) α B) Filter.atTop (nhds (π B))) := by
  have hn_one : 1 ≤ n := NeZero.one_le
  rcases eq_or_lt_of_le hn_one with h1 | h2
  · have hA1 : Integrable (fun a : ℕ ↦ (a : ℝ)) νA := by
      refine ((integrable_const (1 : ℝ)).add hA_int).mono'
        (measurable_of_countable _).aestronglyMeasurable ?_
      filter_upwards with a
      rw [Real.norm_of_nonneg (Nat.cast_nonneg a)]
      dsimp only [Pi.add_apply]
      have hnon : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      nlinarith
    exact pi_stability_one h1.symm νA νS hA_zero hS_supp hA1 hsub
  · exact pi_stability_two_le h2 νA νS hA_zero hS_supp hA_int hsub

end Papers.arxiv_2103_12140
