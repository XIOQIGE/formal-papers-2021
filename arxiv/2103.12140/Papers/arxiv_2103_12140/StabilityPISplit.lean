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

public import Papers.arxiv_2103_12140.DriftPISplit
public import Papers.arxiv_2103_12140.StabilityPI

/-!
# Stability of the Batch-Splitting Persistent-Idle Policy (Theorem 3.4)

Formalization of Theorem 3.4 of `arXiv:2103.12140v1`: under $\lambda < \sum_{i=1}^n \mu_i$
(together with $\mathbb{P}(a(1) = 0) > 0$, $\mathbb{E}[a(1)^2] < \infty$,
$1 \le s_i(1) \le s_{\max}$ a.s., and an admissible splitting rule $f$), the restricted PI-Split
Markov chain on $\mathcal{A}^S$ is positive recurrent, admits a unique stationary probability
distribution $\pi_X^S$, and satisfies $\mathbb{P}^S_\alpha(X^S(t) \in B) \to \pi_X^S(B)$ as
$t \to \infty$ for every $\alpha \in \mathcal{A}^S$ and $B \subseteq \mathcal{A}^S$.

## Main declarations

* `piSplit_stability_one`: Single-server ($n = 1$) stability of PI-Split by exact kernel
  reduction to PI (`piSplitFullKernel_eq_piFullKernel_of_card_le_one`).
* `piSplit_stability_two_le`: Multi-server ($n \ge 2$) stability of PI-Split via
  `piSplit_lem_drift`, `meanSetReturnTime_lt_top_of_sampled_drift`, and `SetReturnRecurrence`.
* `piSplit_stability_theorem`: **Theorem 3.4** for all $n \ge 1$.

## Source correspondence

* `main.tex` (`arXiv:2103.12140v1`), Section 3.4, Theorem 3.4.

## Formalization notes

* `main.tex:1063` in Theorem 3.4 writes $\alpha \in \mathcal{A}$ and $B \subset \mathcal{A}$
  instead of the PI-Split communicating class $\mathcal{A}^S$ (`PIStateSplit`); for general
  admissible splitting rules $f$, $\mathcal{A}$ and $\mathcal{A}^S$ need not coincide.
* `main.tex:1071` assumes $\tau_0^S = 1$ whenever $|I(\alpha)| \ge 2$; this is repaired in
  `ExcursionDriftPISplit` and `DriftPISplit` using the sharp bound $1 \le \tau_0^S \le 1 + a(1)$
  and the matched Lyapunov radius threshold from `exists_piDriftParams`.
-/

public section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2103_12140

/-! ### Stability of PI-Split for $n = 1$ -/

private theorem stability_congr_fullKernel {n : ℕ}
    {κ₁ κ₂ : Kernel (FullState n) (FullState n)} (hκ : κ₁ = κ₂)
    [hM₁ : IsMarkovKernel (κ₁.subtype (measurableSet_reachableSet κ₁))]
    [hM₂ : IsMarkovKernel (κ₂.subtype (measurableSet_reachableSet κ₂))]
    (h :
      (∀ α : reachableSet κ₂,
        (κ₂.subtype (measurableSet_reachableSet κ₂)).IsPositiveRecurrent α) ∧
      (∃! π : Measure (reachableSet κ₂), IsProbabilityMeasure π ∧
        (κ₂.subtype (measurableSet_reachableSet κ₂)).Invariant π) ∧
      (∀ (π : Measure (reachableSet κ₂)), IsProbabilityMeasure π →
        (κ₂.subtype (measurableSet_reachableSet κ₂)).Invariant π →
        ∀ (α : reachableSet κ₂) (B : Set (reachableSet κ₂)),
          Filter.Tendsto
            (fun t : ℕ ↦ ((κ₂.subtype (measurableSet_reachableSet κ₂)) ^ t) α B)
            Filter.atTop (nhds (π B)))) :
    (∀ α : reachableSet κ₁,
      (κ₁.subtype (measurableSet_reachableSet κ₁)).IsPositiveRecurrent α) ∧
    (∃! π : Measure (reachableSet κ₁), IsProbabilityMeasure π ∧
      (κ₁.subtype (measurableSet_reachableSet κ₁)).Invariant π) ∧
    (∀ (π : Measure (reachableSet κ₁)), IsProbabilityMeasure π →
      (κ₁.subtype (measurableSet_reachableSet κ₁)).Invariant π →
      ∀ (α : reachableSet κ₁) (B : Set (reachableSet κ₁)),
        Filter.Tendsto
          (fun t : ℕ ↦ ((κ₁.subtype (measurableSet_reachableSet κ₁)) ^ t) α B)
          Filter.atTop (nhds (π B))) := by
  subst hκ
  have hinst : hM₁ = hM₂ := by
    rcases hM₁ with ⟨_⟩
    rcases hM₂ with ⟨_⟩
    rfl
  refine ⟨fun α ↦ ?_, h.2.1, h.2.2⟩
  rw [hinst]
  exact h.1 α

/-- Stability of the restricted PI-Split Markov chain when $n = 1$. -/
theorem piSplit_stability_one {n smax : ℕ} (hn : n = 1)
    (νA : Measure ℕ) (νB : Measure ℝ) (νS : Fin n → Measure ℕ)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f)
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ)) νA) (hsub : lam νA < ∑ i : Fin n, mu νS i) :
    let _ : IsMarkovKernel (piSplitKernel νA νB νS f) :=
      isMarkovKernel_piSplitKernel νA νB νS f hf
    (∀ α : PIStateSplit νA νB νS f, (piSplitKernel νA νB νS f).IsPositiveRecurrent α) ∧
      (∃! π : Measure (PIStateSplit νA νB νS f),
        IsProbabilityMeasure π ∧ (piSplitKernel νA νB νS f).Invariant π) ∧
      (∀ π, IsProbabilityMeasure π → (piSplitKernel νA νB νS f).Invariant π →
        ∀ (α : PIStateSplit νA νB νS f) (B : Set (PIStateSplit νA νB νS f)),
          Filter.Tendsto (fun t ↦ ((piSplitKernel νA νB νS f) ^ t) α B)
            Filter.atTop (nhds (π B))) := by
  subst hn
  let hM : IsMarkovKernel (piSplitKernel νA νB νS f) :=
    isMarkovKernel_piSplitKernel νA νB νS f hf
  have hfull : piSplitFullKernel νA νB νS f = piFullKernel νA νS := by
    ext α s _
    have hcard : (idleServers α.1).card ≤ 1 := (Finset.card_le_univ _).trans (by simp)
    rw [piSplitFullKernel_eq_piFullKernel_of_card_le_one νA νB νS hf hcard]
  have hM₁ : IsMarkovKernel
      ((piSplitFullKernel νA νB νS f).subtype
        (measurableSet_reachableSet (piSplitFullKernel νA νB νS f))) := by
    rw [← piSplitKernel_def]
    exact hM
  have hM₂ : IsMarkovKernel
      ((piFullKernel νA νS).subtype (measurableSet_reachableSet (piFullKernel νA νS))) := by
    rw [← piKernel_def]
    infer_instance
  have hpi := pi_stability_one rfl νA νS hA_zero hS_supp hA_int hsub
  simp_rw [piKernel_def] at hpi
  have hres := @stability_congr_fullKernel 1
    (piSplitFullKernel νA νB νS f) (piFullKernel νA νS) hfull hM₁ hM₂ hpi
  simpa only [piSplitKernel_def] using hres

/-! ### Stability of PI-Split for $n \ge 2$ and full Theorem 3.4 -/

private theorem piSplit_stability_two_le {n smax : ℕ} (hn : 2 ≤ n)
    (νA : Measure ℕ) (νB : Measure ℝ) (νS : Fin n → Measure ℕ)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f) [IsMarkovKernel (piSplitKernel νA νB νS f)]
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) νA)
    (hsub : lam νA < ∑ i : Fin n, mu νS i) :
    (∀ α : PIStateSplit νA νB νS f, (piSplitKernel νA νB νS f).IsPositiveRecurrent α) ∧
      (∃! π : Measure (PIStateSplit νA νB νS f),
        IsProbabilityMeasure π ∧ (piSplitKernel νA νB νS f).Invariant π) ∧
      (∀ π, IsProbabilityMeasure π → (piSplitKernel νA νB νS f).Invariant π →
        ∀ (α : PIStateSplit νA νB νS f) (B : Set (PIStateSplit νA νB νS f)),
          Filter.Tendsto (fun t ↦ ((piSplitKernel νA νB νS f) ^ t) α B)
            Filter.atTop (nhds (π B))) := by
  have : NeZero n := ⟨by omega⟩
  have hsmax : 1 ≤ smax := by
    obtain ⟨s₀, hs₀⟩ := (hS_supp 0).exists
    exact hs₀.1.trans hs₀.2
  let _ : IsMarkovKernel (piSplitFullKernel νA νB νS f) :=
    isMarkovKernel_piSplitFullKernel νA νB νS f hf
  obtain ⟨γ, ε, A, hγ0, hγ1, hε, hA_fin, hA_ne, hA_sub, hdrift⟩ :=
    piSplit_lem_drift hn hsmax νA νB νS hf hA_zero hS_supp hA_int hsub
  let A_sub : Set (PIStateSplit νA νB νS f) := Subtype.val ⁻¹' A
  have hA_sub_fin : A_sub.Finite := hA_fin.preimage Subtype.coe_injective.injOn
  have hA_sub_ne : A_sub.Nonempty := let ⟨x, hx⟩ := hA_ne; ⟨⟨x, hA_sub hx⟩, hx⟩
  have hτ_ae : ∀ (α : FullState n) (k : ℕ),
      ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α)
        (piSplitFullKernel νA νB νS f)), tauSeq n k ω ≠ ⊤ := fun α k ↦ by
    rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf α]
    filter_upwards [ae_isValidPISplitPath_piSplitPathLaw νA νB νS hf hS_supp α] with ω hω
    exact tauSeq_ne_top_of_isValidPISplitPath hn hf hω k
  have hτ_lt : ∀ (α : FullState n) (k : ℕ),
      ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α)
        (piSplitFullKernel νA νB νS f)),
        WithTop.untopD 0 (tauSeq n k ω) < WithTop.untopD 0 (tauSeq n (k + 1) ω) := fun α k ↦ by
    rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf α]
    filter_upwards [ae_isValidPISplitPath_piSplitPathLaw νA νB νS hf hS_supp α] with ω hω
    exact untopD_tauSeq_lt_succ_of_isValidPISplitPath hn hf hω k
  have hLY_int : ∀ (α : FullState n) (k : ℕ),
      Integrable (fun ω : ℕ → FullState n ↦ lyapunovFun γ (sampledChain n k ω))
        (TauCeti.Probability.markovChainLaw (Measure.dirac α)
          (piSplitFullKernel νA νB νS f)) := fun α k ↦ by
    rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf α]
    exact integrable_lyapunovFun_sampledChain_of_sq hγ0 hγ1
      (piSplitPathLaw_sampledChain_second_moment_le hn νA νB νS hf hS_supp hA_int α k).1
  have hA1 : Integrable (fun a : ℕ ↦ (a : ℝ)) νA := by
    refine ((integrable_const (1 : ℝ)).add hA_int).mono'
      (measurable_of_countable _).aestronglyMeasurable ?_
    filter_upwards with a
    rw [Real.norm_of_nonneg (Nat.cast_nonneg a)]
    dsimp only [Pi.add_apply]
    have hnon : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    nlinarith
  have hτ0_int : ∀ (α : FullState n),
      Integrable (fun ω : ℕ → FullState n ↦ ((WithTop.untopD 0 (tau0 n ω) : ℕ) : ℝ))
        (TauCeti.Probability.markovChainLaw (Measure.dirac α)
          (piSplitFullKernel νA νB νS f)) := fun α ↦ by
    rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf α]
    exact (piSplitPathLaw_tau0_integrable hn νA νB νS hf hS_supp hA1 α).1
  have hΔ_int : ∀ (α : FullState n) (k : ℕ),
      Integrable (fun ω : ℕ → FullState n ↦
          ((WithTop.untopD 0 (tauSeq n (k + 1) ω) : ℕ) : ℝ) -
            ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ))
        (TauCeti.Probability.markovChainLaw (Measure.dirac α)
          (piSplitFullKernel νA νB νS f)) := fun α k ↦
    integrable_tauSeq_sub_of_step (piSplitFullKernel νA νB νS f) α (C_τ := 1 + lam νA)
      (fun β ↦ by simpa only [tauSeq_zero] using hτ_ae β 0) (hτ_ae α)
      (fun β ↦ by
        rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf β]
        exact piSplitPathLaw_tau0_integrable hn νA νB νS hf hS_supp hA1 β)
      k (by
        rw [← piSplitPathLaw_eq_markovChainLaw νA νB νS f hf α]
        exact (piSplitPathLaw_sampledChain_second_moment_le hn νA νB νS hf hS_supp hA_int α k).1)
  have hret : ∀ a ∈ A_sub, (piSplitKernel νA νB νS f).meanSetReturnTime A_sub a < ⊤ :=
    meanSetReturnTime_lt_top_of_sampled_drift (piSplitFullKernel νA νB νS f)
      (piSplitKernel νA νB νS f) (piSplitKernel_def νA νB νS f) A hε hτ_ae hτ_lt
      hLY_int hΔ_int hτ0_int
      (fun k α hα ↦ by simpa [piSplitPathLaw_eq_markovChainLaw] using hdrift k hα)
  have hirr : (piSplitKernel νA νB νS f).IsIrreducible Measure.count :=
    isIrreducible_piSplitKernel νA νB νS f hf hA_zero hS_supp
  have haper : (piSplitKernel νA νB νS f).IsAperiodic :=
    isAperiodic_piSplitKernel νA νB νS f hf hA_zero hS_supp
  refine ⟨fun α ↦ Kernel.isPositiveRecurrent_of_meanSetReturnTime_lt_top
      (piSplitKernel νA νB νS f) A_sub hA_sub_fin hA_sub_ne hret α, ?_, fun π _ hπ α B ↦
      Kernel.tendsto_pow_apply_of_meanSetReturnTime_lt_top (piSplitKernel νA νB νS f) haper
        A_sub hA_sub_fin hA_sub_ne hret hπ α (Set.to_countable B).measurableSet⟩
  exact Kernel.existsUnique_invariant_probabilityMeasure_of_meanSetReturnTime_lt_top
    (piSplitKernel νA νB νS f) A_sub hA_sub_fin hA_sub_ne hret

/-- **Theorem 3.4**: under the subcriticality condition $\lambda <
\sum_{i=1}^n \mu_i$ (with $\mathbb{P}(a(1) = 0) > 0$, $\mathbb{E}[a(1)^2] < \infty$,
$1 \le s_i(1) \le s_{\max}$ a.s., and an admissible splitting rule $f$), the PI-Split Markov chain
on its communicating class $\mathcal{A}^S$ is (i) positive recurrent, (ii) has a unique
stationary distribution $\pi_X^S$, and (iii) satisfies
$\mathbb{P}^S_\alpha(X^S(t) \in B) \to \pi_X^S(B)$ as $t \to \infty$ for every
$\alpha \in \mathcal{A}^S$ and $B \subseteq \mathcal{A}^S$. -/
theorem piSplit_stability_theorem {n smax : ℕ} [NeZero n]
    (νA : Measure ℕ) (νB : Measure ℝ) (νS : Fin n → Measure ℕ)
    {f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ)}
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νB] [∀ i, IsProbabilityMeasure (νS i)]
    (hf : IsValidSplitRule f)
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) νA)
    (hsub : lam νA < ∑ i : Fin n, mu νS i) :
    let _ : IsMarkovKernel (piSplitKernel νA νB νS f) :=
      isMarkovKernel_piSplitKernel νA νB νS f hf
    (∀ α : PIStateSplit νA νB νS f, (piSplitKernel νA νB νS f).IsPositiveRecurrent α) ∧
      (∃! π : Measure (PIStateSplit νA νB νS f),
        IsProbabilityMeasure π ∧ (piSplitKernel νA νB νS f).Invariant π) ∧
      (∀ (π : Measure (PIStateSplit νA νB νS f)), IsProbabilityMeasure π →
        (piSplitKernel νA νB νS f).Invariant π →
        ∀ (α : PIStateSplit νA νB νS f) (B : Set (PIStateSplit νA νB νS f)),
          Filter.Tendsto (fun t : ℕ ↦ ((piSplitKernel νA νB νS f) ^ t) α B)
            Filter.atTop (nhds (π B))) := by
  let _ : IsMarkovKernel (piSplitKernel νA νB νS f) :=
    isMarkovKernel_piSplitKernel νA νB νS f hf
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
    exact piSplit_stability_one h1.symm νA νB νS hf hA_zero hS_supp hA1 hsub
  · exact piSplit_stability_two_le h2 νA νB νS hf hA_zero hS_supp hA_int hsub

end Papers.arxiv_2103_12140
