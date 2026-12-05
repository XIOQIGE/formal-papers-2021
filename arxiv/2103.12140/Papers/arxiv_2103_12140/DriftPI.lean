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

public import Papers.arxiv_2103_12140.ExcursionDriftPI
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Sampled-Chain Lyapunov Drift for Persistent-Idle (Lemma 3.3)

Formalization of Lemma 3.3 of `arXiv:2103.12140v1`: multi-excursion quadratic moment growth bounds
for the sampled chain $Y_k = X(\tau_k)$, the generic strong-Markov conditional expectation lifting
from single-excursion drift to the tie-breaker stopping-time $\sigma$-algebra
$\mathcal{F}^{\xi}_{\tau_k}$, and the sampled-chain negative drift criterion outside the finite
nonempty set $A = \mathcal{A} \cap B(\mathcal{C})$.

## Main declarations

* `piFiniteSet`: Finite nonempty target set $A = \mathcal{A} \cap B(\mathcal{C})$.
* `sampledChain_second_moment_le_of_step`, `integrable_lyapunovFun_sampledChain_of_sq`,
  `integrable_tauSeq_sub_of_step`: Generic multi-excursion $L^2$ and integrability bounds under
  any Markov kernel on `FullState n`.
* `condExp_sampledChain_drift_of_single_excursion`: Generic lifting of single-excursion drift
  (conditioned on $LI(1) = l_0$) to the sampled-chain conditional drift inequality with respect to
  $\mathcal{F}^{\xi}_{\tau_k}$.
* `piPathLaw_sampledChain_second_moment_le`, `pi_drift_at_params`, `pi_lem_drift`: Multi-excursion
  quadratic moment bound and Lemma 3.3 for the PI Markov chain ($2 \le n$).

## Source correspondence

* `main.tex` (`arXiv:2103.12140v1`), Section 3.3, Lemma 3.3, and Eq. (44)–(45).

## Formalization notes

* Eq. (45) (`main.tex:782`) bounds $\mathbb{E}_\alpha[\mathcal{L}(X(\tau_0))]$ by
  $B (\max_i \alpha_i)^2$, which vanishes at the empty state $\alpha = (0, \dots, 0, l)$. We prove
  the sharp bound in $\max(\max_i \alpha_i, 1)^2$ via `piExc_second_moment_le`.
-/

public section

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2103_12140

/-! ### Finite target set $A = \mathcal{A} \cap B(\mathcal{C})$ -/

/-- Finite target set $A = \mathcal{A} \cap B(\mathcal{C})$ inside the PI communicating class. -/
noncomputable def piFiniteSet {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    (C_set : ℝ) : Set (FullState n) :=
  reachableSet (piFullKernel νA νS) ∩ lyapunovBall C_set

@[simp] theorem mem_piFiniteSet_iff {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    (C_set : ℝ) (α : FullState n) :
    α ∈ piFiniteSet νA νS C_set ↔
      α ∈ reachableSet (piFullKernel νA νS) ∧ α ∈ lyapunovBall C_set := by
  rfl

theorem finite_piFiniteSet {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ) (C_set : ℝ) :
    (piFiniteSet νA νS C_set).Finite :=
  (finite_lyapunovBall n C_set).subset Set.inter_subset_right

theorem nonempty_piFiniteSet {n smax : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [NeZero n] [∀ i, IsProbabilityMeasure (νS i)]
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    {C_set : ℝ} (hC : 0 ≤ C_set) :
    (piFiniteSet νA νS C_set).Nonempty :=
  ⟨emptyState 0, (mem_piFiniteSet_iff _ _ _ _).mpr
    ⟨emptyState_mem_reachableSet hA_zero hS_supp 0, emptyState_mem_lyapunovBall hC 0⟩⟩

theorem piFiniteSet_subset_reachableSet {n : ℕ} (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    (C_set : ℝ) :
    piFiniteSet νA νS C_set ⊆ reachableSet (piFullKernel νA νS) :=
  Set.inter_subset_left

/-! ### Generic sampled-chain shift, moment, and $\mathcal{F}^\xi_{\tau_k}$ identities -/

private lemma measurable_untopD_tau0 (n : ℕ) :
    Measurable (fun ω : ℕ → FullState n ↦ WithTop.untopD 0 (tau0 n ω)) :=
  (measurable_of_countable (WithTop.untopD (0 : ℕ))).comp
    ((isStoppingTime_tau0 n).measurable.mono (isStoppingTime_tau0 n).measurableSpace_le le_rfl)

private lemma measurable_untopD_tauSeq (n k : ℕ) :
    Measurable (fun ω : ℕ → FullState n ↦ WithTop.untopD 0 (tauSeq n k ω)) :=
  (measurable_of_countable (WithTop.untopD (0 : ℕ))).comp
    ((isStoppingTime_tauSeq n k).measurable.mono
      (isStoppingTime_tauSeq n k).measurableSpace_le le_rfl)

private lemma measurable_sampledChain (n k : ℕ) :
    Measurable (sampledChain n k) := by
  intro s _
  have heq : sampledChain n k ⁻¹' s =
      ⋃ t : ℕ, {ω : ℕ → FullState n | WithTop.untopD 0 (tauSeq n k ω) = t} ∩
        {ω : ℕ → FullState n | ω t ∈ s} := by
    ext ω
    simp [sampledChain_def]
  rw [heq]
  exact MeasurableSet.iUnion fun t ↦
    (measurable_untopD_tauSeq n k (measurableSet_singleton t)).inter
      ((measurable_pi_apply t) (Set.to_countable s).measurableSet)

private lemma measurable_of_seg {n : ℕ} {β : Type*} [MeasurableSpace β]
    (φ : (Σ T : ℕ, Fin (T + 1) → FullState n) → β) : Measurable φ := by
  intro s _
  change MeasurableSet[⨅ T, MeasurableSpace.map (Sigma.mk T) inferInstance] (φ ⁻¹' s)
  rw [MeasurableSpace.measurableSet_iInf]
  intro T
  exact show MeasurableSet[inferInstance] (Sigma.mk T ⁻¹' (φ ⁻¹' s)) from
    (Set.to_countable _).measurableSet

private lemma hittingAfter_changeSet_add' (n t₀ : ℕ) (ω : ℕ → FullState n) :
    hittingAfter (fun t (x : ℕ → FullState n) ↦ x t) (changeSet n) (t₀ + 1) ω =
      (t₀ : WithTop ℕ) + tau0 n ((TauCeti.Probability.shift (FullState n))^[t₀] ω) := by
  have hshift : ((TauCeti.Probability.shift (FullState n))^[t₀] ω) = fun m ↦ ω (t₀ + m) := by
    funext m
    simp [TauCeti.Probability.shift_iterate_apply, Nat.add_comm]
  rw [hshift]
  cases hτ : tau0 n (fun m ↦ ω (t₀ + m)) with
  | top =>
    rw [tau0_def, MeasureTheory.hittingAfter_eq_top_iff] at hτ
    rw [WithTop.add_top, MeasureTheory.hittingAfter_eq_top_iff]
    intro t ht
    obtain ⟨m, rfl⟩ : ∃ m, t = t₀ + m := ⟨t - t₀, by omega⟩
    exact hτ m (by omega)
  | coe m₀ =>
    have hτ_ne : hittingAfter (fun t (x : ℕ → FullState n) ↦ x t) (changeSet n) 1
        (fun m ↦ ω (t₀ + m)) ≠ ⊤ := by
      rw [← tau0_def, hτ]; exact WithTop.coe_ne_top
    have hm1 : 1 ≤ m₀ := by
      have := MeasureTheory.le_hittingAfter
        (u := fun t (x : ℕ → FullState n) ↦ x t) (s := changeSet n) (n := 1)
        (fun m ↦ ω (t₀ + m))
      rw [← tau0_def, hτ] at this
      exact WithTop.coe_le_coe.mp this
    have hmem : ω (t₀ + m₀) ∈ changeSet n := by
      have hm := MeasureTheory.hittingAfter_mem_set_of_ne_top hτ_ne
      have hun : (hittingAfter (fun t (x : ℕ → FullState n) ↦ x t) (changeSet n) 1
          (fun m ↦ ω (t₀ + m))).untopA = m₀ := by
        rw [WithTop.untopA_eq_untop hτ_ne, ← WithTop.coe_inj, WithTop.coe_untop, ← tau0_def, hτ]
      rwa [hun] at hm
    have hnot : ∀ r, 1 ≤ r → r < m₀ → ω (t₀ + r) ∉ changeSet n := fun r hr1 hrt ↦
      MeasureTheory.notMem_of_lt_hittingAfter
        (u := fun t (x : ℕ → FullState n) ↦ x t) (ω := fun m ↦ ω (t₀ + m))
        (by rw [← tau0_def, hτ]; exact WithTop.coe_lt_coe.mpr hrt) hr1
    have hle := MeasureTheory.hittingAfter_le_of_mem
      (u := fun t (x : ℕ → FullState n) ↦ x t) (by omega : t₀ + 1 ≤ t₀ + m₀) hmem
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    have hd_le : d ≤ t₀ + m₀ := WithTop.coe_le_coe.mp (hd ▸ hle)
    have hd_ge : t₀ + 1 ≤ d := WithTop.coe_le_coe.mp
      (hd ▸ MeasureTheory.le_hittingAfter
        (u := fun t (x : ℕ → FullState n) ↦ x t) (s := changeSet n) (n := t₀ + 1) ω)
    have hd_mem : ω d ∈ changeSet n := by
      have hne : hittingAfter (fun t (x : ℕ → FullState n) ↦ x t) (changeSet n) (t₀ + 1) ω ≠
          ⊤ := by
        rw [← hd]; exact WithTop.coe_ne_top
      have hm := MeasureTheory.hittingAfter_mem_set_of_ne_top hne
      have hun : (hittingAfter (fun t (x : ℕ → FullState n) ↦ x t) (changeSet n)
          (t₀ + 1) ω).untopA = d := by
        rw [WithTop.untopA_eq_untop hne, ← WithTop.coe_inj, WithTop.coe_untop, ← hd]
      rwa [hun] at hm
    have hd_eq : d = t₀ + m₀ := by
      by_contra hne
      have hlt : d - t₀ < m₀ := by omega
      have := hnot (d - t₀) (by omega) hlt
      rw [show t₀ + (d - t₀) = d by omega] at this
      exact this hd_mem
    rw [← hd, hd_eq]
    norm_cast

private lemma tauSeq_succ_shift_eq {n k t₀ : ℕ} {ω : ℕ → FullState n}
    (hτ : tauSeq n k ω = (t₀ : WithTop ℕ))
    (hη : tau0 n ((TauCeti.Probability.shift (FullState n))^[t₀] ω) ≠ ⊤) :
    tauSeq n (k + 1) ω =
      ((t₀ + WithTop.untopD 0 (tau0 n ((TauCeti.Probability.shift (FullState n))^[t₀] ω)) : ℕ) :
        WithTop ℕ) ∧
      sampledChain n (k + 1) ω =
        sampledChain n 0 ((TauCeti.Probability.shift (FullState n))^[t₀] ω) ∧
      ((WithTop.untopD 0 (tauSeq n (k + 1) ω) : ℕ) : ℝ) -
          ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ) =
        ((WithTop.untopD 0
          (tau0 n ((TauCeti.Probability.shift (FullState n))^[t₀] ω)) : ℕ) : ℝ) := by
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hη
  have hτ_succ : tauSeq n (k + 1) ω = ((t₀ + d : ℕ) : WithTop ℕ) := by
    rw [tauSeq_succ_coe hτ, hittingAfter_changeSet_add', ← hd]
    norm_cast
  have hd_untop : WithTop.untopD 0 (tau0 n ((TauCeti.Probability.shift (FullState n))^[t₀] ω)) =
      d := by
    rw [← hd, WithTop.untopD_coe]
  refine ⟨by rw [hd_untop]; exact hτ_succ, ?_, ?_⟩
  · rw [sampledChain_def, sampledChain_def, tauSeq_zero, hτ_succ, hd_untop]
    change ω (WithTop.untopD 0 (WithTop.some (t₀ + d))) =
      ((TauCeti.Probability.shift (FullState n))^[t₀] ω) (WithTop.untopD 0 (WithTop.some d))
    rw [WithTop.untopD_coe, WithTop.untopD_coe, TauCeti.Probability.shift_iterate_apply]
    congr 1
    omega
  · rw [hτ_succ, hτ, hd_untop]
    change ((WithTop.untopD 0 (WithTop.some (t₀ + d)) : ℕ) : ℝ) -
        ((WithTop.untopD 0 (WithTop.some t₀) : ℕ) : ℝ) = (d : ℝ)
    rw [WithTop.untopD_coe, WithTop.untopD_coe, Nat.cast_add]
    ring

private lemma stoppedValue_tauSeq_eq_sampledChain {n k : ℕ} {ω : ℕ → FullState n}
    (hτ : tauSeq n k ω ≠ ⊤) :
    stoppedValue (fun m (x : ℕ → FullState n) ↦ x m) (tauSeq n k) ω = sampledChain n k ω := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hτ
  have hun : (tauSeq n k ω).untopA = t := by
    rw [WithTop.untopA_eq_untop hτ, ← WithTop.coe_inj, WithTop.coe_untop, ← ht]
  rw [MeasureTheory.stoppedValue, hun, sampledChain_def, ← ht, WithTop.untopD_coe]

private lemma measurable_shift_stoppedValue (n k : ℕ) :
    Measurable
      (stoppedValue (fun m ↦ (TauCeti.Probability.shift (FullState n))^[m]) (tauSeq n k)) :=
  measurable_stoppedValue_of_countable
    (fun m ↦ TauCeti.Probability.measurable_shift_iterate m)
    ((isStoppingTime_tauSeq n k).measurable.mono
      (isStoppingTime_tauSeq n k).measurableSpace_le le_rfl)

private lemma ae_sampledChain_succ_eq_shift {n k : ℕ}
    (κ : Kernel (FullState n) (FullState n)) [IsMarkovKernel κ]
    (α : FullState n)
    (hτ0_ae : ∀ β : FullState n,
      ∀ᵐ η ∂(TauCeti.Probability.markovChainLaw (Measure.dirac β) κ), tau0 n η ≠ ⊤)
    (hτ_ae : ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α) κ), tauSeq n k ω ≠ ⊤) :
    let P := TauCeti.Probability.markovChainLaw (Measure.dirac α) κ
    let θ : (ℕ → FullState n) → (ℕ → FullState n) :=
      stoppedValue (fun m ↦ (TauCeti.Probability.shift (FullState n))^[m]) (tauSeq n k)
    (P.map θ =
      (P.map (sampledChain n k)).bind κ.markovChainKernel) ∧
    (∀ᵐ ω ∂P,
      tau0 n (θ ω) ≠ ⊤ ∧
      sampledChain n (k + 1) ω = sampledChain n 0 (θ ω) ∧
      ((WithTop.untopD 0 (tauSeq n (k + 1) ω) : ℕ) : ℝ) -
          ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ) =
        ((WithTop.untopD 0 (tau0 n (θ ω)) : ℕ) : ℝ)) := by
  intro P θ
  have hθ_meas : Measurable θ := measurable_shift_stoppedValue n k
  have h_smp : P.map θ =
      TauCeti.Probability.markovChainLaw (P.map (sampledChain n k)) κ := by
    have hraw := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_of_ae_ne_top
      (Measure.dirac α) κ (natFiltration_def n ▸ isStoppingTime_tauSeq n k) hτ_ae
      MeasurableSet.univ
    simp only [Measure.restrict_univ] at hraw
    have hcongr : P.map (stoppedValue (fun m (x : ℕ → FullState n) ↦ x m) (tauSeq n k)) =
        P.map (sampledChain n k) :=
      Measure.map_congr (hτ_ae.mono fun ω hω ↦ stoppedValue_tauSeq_eq_sampledChain hω)
    exact hraw.trans (by rw [hcongr])
  have hbind : P.map θ = (P.map (sampledChain n k)).bind κ.markovChainKernel := by
    rw [h_smp, Measure.markovChainLaw_eq_comp]
  have hτ0_nu : ∀ᵐ η ∂(P.map θ), tau0 n η ≠ ⊤ := by
    rw [hbind, ae_iff]
    have hm_ne : MeasurableSet {η : ℕ → FullState n | ¬ tau0 n η ≠ ⊤} := by
      have hmeas_tau0 : Measurable (tau0 n) :=
        (isStoppingTime_tau0 n).measurable.mono (isStoppingTime_tau0 n).measurableSpace_le le_rfl
      convert hmeas_tau0 (measurableSet_singleton ⊤) using 1
      ext η
      simp
    rw [Measure.bind_apply hm_ne κ.markovChainKernel.measurable.aemeasurable]
    have hzero : ∀ β : FullState n,
        κ.markovChainKernel β {η : ℕ → FullState n | ¬ tau0 n η ≠ ⊤} = 0 := fun β ↦ by
      rw [Kernel.markovChainKernel_apply, ← ae_iff]
      exact hτ0_ae β
    simp only [not_ne_iff] at hzero
    simp only [not_ne_iff, hzero, lintegral_zero]
  have hτ0_shift_ae : ∀ᵐ ω ∂P, tau0 n (θ ω) ≠ ⊤ :=
    ae_of_ae_map hθ_meas.aemeasurable hτ0_nu
  refine ⟨hbind, ?_⟩
  filter_upwards [hτ_ae, hτ0_shift_ae] with ω hω_τ hω_η
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hω_τ
  have hθ_eq : θ ω = (TauCeti.Probability.shift (FullState n))^[t] ω := by
    have hun : (tauSeq n k ω).untopA = t := by
      rw [WithTop.untopA_eq_untop hω_τ, ← WithTop.coe_inj, WithTop.coe_untop, ht]
    dsimp only [θ]
    rw [MeasureTheory.stoppedValue, hun]
  rw [hθ_eq] at hω_η ⊢
  obtain ⟨_, hsamp, hsub⟩ := tauSeq_succ_shift_eq ht.symm hω_η
  exact ⟨hω_η, hsamp, hsub⟩

/-- Generic inductive $L^2$ moment growth bound for the sampled chain $Y_k = X(\tau_k)$ under
any Markov kernel $\kappa$ on `FullState n`. -/
theorem sampledChain_second_moment_le_of_step {n : ℕ}
    (κ : Kernel (FullState n) (FullState n)) [IsMarkovKernel κ]
    (α : FullState n) {C : ℝ} (hC : 0 ≤ C)
    (hτ0_ae : ∀ β : FullState n,
      ∀ᵐ η ∂(TauCeti.Probability.markovChainLaw (Measure.dirac β) κ), tau0 n η ≠ ⊤)
    (hτ_ae : ∀ k : ℕ,
      ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α) κ), tauSeq n k ω ≠ ⊤)
    (hstep : ∀ β : FullState n,
      Integrable (fun η : ℕ → FullState n ↦ (max (maxQueue (sampledChain n 0 η).1) 1 : ℝ) ^ 2)
        (TauCeti.Probability.markovChainLaw (Measure.dirac β) κ) ∧
      ∫ η : ℕ → FullState n, (max (maxQueue (sampledChain n 0 η).1) 1 : ℝ) ^ 2
          ∂(TauCeti.Probability.markovChainLaw (Measure.dirac β) κ) ≤
        C * (max (maxQueue β.1) 1 : ℝ) ^ 2) :
    ∀ k : ℕ,
      Integrable (fun ω : ℕ → FullState n ↦ (max (maxQueue (sampledChain n k ω).1) 1 : ℝ) ^ 2)
        (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ) ∧
      ∫ ω : ℕ → FullState n, (max (maxQueue (sampledChain n k ω).1) 1 : ℝ) ^ 2
          ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α) κ) ≤
        C ^ (k + 1) * (max (maxQueue α.1) 1 : ℝ) ^ 2 := by
  let P := TauCeti.Probability.markovChainLaw (Measure.dirac α) κ
  let g : FullState n → ℝ := fun β ↦ (max (maxQueue β.1) 1 : ℝ) ^ 2
  have hg_meas : Measurable g := measurable_of_countable g
  intro k
  induction k with
  | zero =>
    simpa only [zero_add, pow_one] using hstep α
  | succ k ih =>
    obtain ⟨ih_int, ih_le⟩ := ih
    let θ : (ℕ → FullState n) → (ℕ → FullState n) :=
      stoppedValue (fun m ↦ (TauCeti.Probability.shift (FullState n))^[m]) (tauSeq n k)
    have hθ_meas : Measurable θ := measurable_shift_stoppedValue n k
    obtain ⟨hbind, hae⟩ := ae_sampledChain_succ_eq_shift κ α hτ0_ae (hτ_ae k)
    let ν_k : Measure (FullState n) := P.map (sampledChain n k)
    have hν_int : Integrable g ν_k :=
      (integrable_map_measure hg_meas.aestronglyMeasurable
        (measurable_sampledChain n k).aemeasurable).mpr ih_int
    have hinner_meas : Measurable (fun η : ℕ → FullState n ↦ g (sampledChain n 0 η)) :=
      hg_meas.comp (measurable_sampledChain n 0)
    have hbound_int : Integrable (fun β : FullState n ↦
        ∫ η : ℕ → FullState n, ‖g (sampledChain n 0 η)‖ ∂κ.markovChainKernel β) ν_k := by
      refine (hν_int.const_mul C).mono'
        (measurable_of_countable _).aestronglyMeasurable ?_
      filter_upwards with β
      have hnn : 0 ≤ ∫ η : ℕ → FullState n, ‖g (sampledChain n 0 η)‖ ∂κ.markovChainKernel β :=
        integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      have hcongr : ∫ η : ℕ → FullState n, ‖g (sampledChain n 0 η)‖ ∂κ.markovChainKernel β =
          ∫ η : ℕ → FullState n, g (sampledChain n 0 η) ∂κ.markovChainKernel β :=
        integral_congr_ae (Filter.Eventually.of_forall fun η ↦
          Real.norm_of_nonneg (sq_nonneg _))
      rw [hcongr, Kernel.markovChainKernel_apply]
      exact (hstep β).2
    have hint_bind :
        Integrable (fun η ↦ g (sampledChain n 0 η)) (ν_k.bind κ.markovChainKernel) := by
      rw [Measure.integrable_bind_iff κ.markovChainKernel.measurable
        hinner_meas.aestronglyMeasurable]
      refine ⟨Filter.Eventually.of_forall fun β ↦ ?_, hbound_int⟩
      rw [Kernel.markovChainKernel_apply]
      exact (hstep β).1
    have hint_comp : Integrable (fun ω ↦ g (sampledChain n 0 (θ ω))) P := by
      rw [← hbind] at hint_bind
      exact (integrable_map_measure hinner_meas.aestronglyMeasurable hθ_meas.aemeasurable).mp
        hint_bind
    have hae_eq : (fun ω ↦ g (sampledChain n (k + 1) ω)) =ᵐ[P]
        fun ω ↦ g (sampledChain n 0 (θ ω)) :=
      hae.mono fun ω hω ↦ by dsimp only [θ]; rw [hω.2.1]
    have hint_succ : Integrable (fun ω ↦ g (sampledChain n (k + 1) ω)) P :=
      hint_comp.congr hae_eq.symm
    refine ⟨hint_succ, ?_⟩
    have hint_eq : ∫ ω, g (sampledChain n (k + 1) ω) ∂P =
        ∫ β, (∫ η, g (sampledChain n 0 η) ∂κ.markovChainKernel β) ∂ν_k := by
      rw [integral_congr_ae hae_eq,
        ← integral_map hθ_meas.aemeasurable hinner_meas.aestronglyMeasurable,
        hbind, Measure.integral_bind κ.markovChainKernel.measurable.aemeasurable hint_bind]
    have houter_int : Integrable (fun β ↦ ∫ η, g (sampledChain n 0 η) ∂κ.markovChainKernel β) ν_k :=
      Measure.integrable_integral_bind κ.markovChainKernel.measurable hint_bind
    calc
      ∫ ω, g (sampledChain n (k + 1) ω) ∂P
          = ∫ β, (∫ η, g (sampledChain n 0 η) ∂κ.markovChainKernel β) ∂ν_k := hint_eq
      _ ≤ ∫ β, C * g β ∂ν_k := by
          refine integral_mono houter_int (hν_int.const_mul C) fun β ↦ ?_
          rw [Kernel.markovChainKernel_apply]
          exact (hstep β).2
      _ = C * ∫ ω, g (sampledChain n k ω) ∂P := by
          rw [integral_const_mul,
            integral_map (measurable_sampledChain n k).aemeasurable hg_meas.aestronglyMeasurable]
      _ ≤ C * (C ^ (k + 1) * g α) := mul_le_mul_of_nonneg_left ih_le hC
      _ = C ^ (k + 2) * g α := by rw [pow_succ']; ring

/-- Integrability of $\mathcal{L}(Y_k)$ deduced from the $L^2$ sampled-chain moment bound. -/
theorem integrable_lyapunovFun_sampledChain_of_sq {n : ℕ}
    {P : Measure (ℕ → FullState n)} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {k : ℕ}
    (hsq : Integrable (fun ω : ℕ → FullState n ↦ (max (maxQueue (sampledChain n k ω).1) 1 : ℝ) ^ 2)
      P) :
    Integrable (fun ω : ℕ → FullState n ↦ lyapunovFun γ (sampledChain n k ω)) P := by
  refine (hsq.const_mul (n : ℝ)).mono'
    ((measurable_of_countable (lyapunovFun γ)).comp
      (measurable_sampledChain n k)).aestronglyMeasurable
    ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (lyapunovFun_nonneg γ _)]
  exact lyapunovFun_le_mul_sq hγ0 hγ1 _

/-- Generic integrability of the excursion duration $\tau_{k+1} - \tau_k$ from a quadratic
bound on single-excursion duration moments. -/
theorem integrable_tauSeq_sub_of_step {n : ℕ}
    (κ : Kernel (FullState n) (FullState n)) [IsMarkovKernel κ]
    (α : FullState n) {C_τ : ℝ}
    (hτ0_ae : ∀ β : FullState n,
      ∀ᵐ η ∂(TauCeti.Probability.markovChainLaw (Measure.dirac β) κ), tau0 n η ≠ ⊤)
    (hτ_ae : ∀ k : ℕ,
      ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α) κ), tauSeq n k ω ≠ ⊤)
    (hτ0_step : ∀ β : FullState n,
      Integrable (fun η : ℕ → FullState n ↦ ((WithTop.untopD 0 (tau0 n η) : ℕ) : ℝ))
        (TauCeti.Probability.markovChainLaw (Measure.dirac β) κ) ∧
      ∫ η : ℕ → FullState n, ((WithTop.untopD 0 (tau0 n η) : ℕ) : ℝ)
          ∂(TauCeti.Probability.markovChainLaw (Measure.dirac β) κ) ≤
        C_τ * (max (maxQueue β.1) 1 : ℝ) ^ 2)
    (k : ℕ)
    (hsq_k : Integrable (fun ω : ℕ → FullState n ↦
        (max (maxQueue (sampledChain n k ω).1) 1 : ℝ) ^ 2)
      (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ)) :
    Integrable (fun ω : ℕ → FullState n ↦
        ((WithTop.untopD 0 (tauSeq n (k + 1) ω) : ℕ) : ℝ) -
          ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ))
      (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ) := by
  let P := TauCeti.Probability.markovChainLaw (Measure.dirac α) κ
  let θ : (ℕ → FullState n) → (ℕ → FullState n) :=
    stoppedValue (fun m ↦ (TauCeti.Probability.shift (FullState n))^[m]) (tauSeq n k)
  have hθ_meas : Measurable θ := measurable_shift_stoppedValue n k
  obtain ⟨hbind, hae⟩ := ae_sampledChain_succ_eq_shift κ α hτ0_ae (hτ_ae k)
  let ν_k : Measure (FullState n) := P.map (sampledChain n k)
  let g : FullState n → ℝ := fun β ↦ (max (maxQueue β.1) 1 : ℝ) ^ 2
  have hν_int : Integrable g ν_k :=
    (integrable_map_measure (measurable_of_countable g).aestronglyMeasurable
      (measurable_sampledChain n k).aemeasurable).mpr hsq_k
  let d0 : (ℕ → FullState n) → ℝ := fun η ↦ ((WithTop.untopD 0 (tau0 n η) : ℕ) : ℝ)
  have hd0_meas : Measurable d0 :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_untopD_tau0 n)
  have hbound_int : Integrable (fun β : FullState n ↦
      ∫ η : ℕ → FullState n, ‖d0 η‖ ∂κ.markovChainKernel β) ν_k := by
    refine (hν_int.const_mul C_τ).mono' (measurable_of_countable _).aestronglyMeasurable ?_
    filter_upwards with β
    have hnn : 0 ≤ ∫ η : ℕ → FullState n, ‖d0 η‖ ∂κ.markovChainKernel β :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have hcongr : ∫ η : ℕ → FullState n, ‖d0 η‖ ∂κ.markovChainKernel β =
        ∫ η : ℕ → FullState n, d0 η ∂κ.markovChainKernel β :=
      integral_congr_ae (Filter.Eventually.of_forall fun η ↦
        Real.norm_of_nonneg (by dsimp only [d0]; exact Nat.cast_nonneg _))
    rw [hcongr, Kernel.markovChainKernel_apply]
    exact (hτ0_step β).2
  have hint_bind : Integrable d0 (ν_k.bind κ.markovChainKernel) := by
    rw [Measure.integrable_bind_iff κ.markovChainKernel.measurable hd0_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun β ↦ ?_, hbound_int⟩
    rw [Kernel.markovChainKernel_apply]
    exact (hτ0_step β).1
  have hint_comp : Integrable (fun ω ↦ d0 (θ ω)) P := by
    rw [← hbind] at hint_bind
    exact (integrable_map_measure hd0_meas.aestronglyMeasurable hθ_meas.aemeasurable).mp hint_bind
  have hae_eq : (fun ω : ℕ → FullState n ↦
      ((WithTop.untopD 0 (tauSeq n (k + 1) ω) : ℕ) : ℝ) -
        ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ)) =ᵐ[P] fun ω ↦ d0 (θ ω) :=
    hae.mono fun ω hω ↦ hω.2.2
  exact hint_comp.congr hae_eq.symm

/-! ### Stopping-time $\sigma$-algebra $\mathcal{F}^{\xi}_{\tau_k}$ decomposition -/

private lemma measurableSet_xiFiltration_inter_eq (n t : ℕ) {C : Set (ℕ → FullState n)}
    (hC : MeasurableSet[xiFiltration n t] C) (l₀ : Fin n) :
    ∃ E : Set (ℕ → FullState n), MeasurableSet[natFiltration n t] E ∧
      C ∩ {ω | (ω (t + 1)).2 = l₀} = E ∩ {ω | (ω (t + 1)).2 = l₀} := by
  let φ : (ℕ → FullState n) → Fin n := fun ω ↦ (ω (t + 1)).2
  let M : MeasurableSpace (ℕ → FullState n) :=
    { MeasurableSet' := fun S ↦ ∀ l : Fin n, ∃ E : Set (ℕ → FullState n),
        MeasurableSet[natFiltration n t] E ∧
          S ∩ φ ⁻¹' {l} = E ∩ φ ⁻¹' {l}
      measurableSet_empty := fun _ ↦
        ⟨∅, @MeasurableSet.empty _ (natFiltration n t), by simp⟩
      measurableSet_compl := fun S hS l ↦ by
        obtain ⟨E, hE, hEq⟩ := hS l
        refine ⟨Eᶜ, @MeasurableSet.compl _ _ (natFiltration n t) hE, ?_⟩
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun hEω ↦ h1 ?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun hSω ↦ h1 ?_, h2⟩⟩
        · have : ω ∈ E ∩ φ ⁻¹' {l} := ⟨hEω, h2⟩
          rw [← hEq] at this
          exact this.1
        · have : ω ∈ S ∩ φ ⁻¹' {l} := ⟨hSω, h2⟩
          rw [hEq] at this
          exact this.1
      measurableSet_iUnion := fun f hf l ↦ by
        choose E hE hEq using fun i ↦ hf i l
        refine ⟨⋃ i, E i, @MeasurableSet.iUnion _ _ (natFiltration n t) _ _ hE, ?_⟩
        rw [Set.iUnion_inter, Set.iUnion_inter]
        exact Set.iUnion_congr fun i ↦ hEq i }
  have hle : xiFiltration n t ≤ M := by
    rw [xiFiltration_def]
    refine sup_le (fun S hS _ ↦ ⟨S, hS, rfl⟩) ?_
    rintro _ ⟨T, -, rfl⟩ l
    by_cases hl : l ∈ T
    · refine ⟨Set.univ, @MeasurableSet.univ _ (natFiltration n t), ?_⟩
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ,
        true_and, φ]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hl, h⟩⟩
    · refine ⟨∅, @MeasurableSet.empty _ (natFiltration n t), ?_⟩
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, false_and, iff_false, not_and, φ]
      intro hT h
      exact hl (h ▸ hT)
  exact hle C hC l₀

private lemma measurableSet_sampledChain_preimage_le' {n k m : ℕ} (B : Set (FullState n)) :
    MeasurableSet[natFiltration n m] ({ω | tauSeq n k ω ≤ m} ∩ sampledChain n k ⁻¹' B) := by
  have heq : {ω | tauSeq n k ω ≤ m} ∩ sampledChain n k ⁻¹' B = ⋃ t ∈ Finset.Icc 1 m,
      ({ω | tauSeq n k ω = (t : WithTop ℕ)} ∩ {ω : ℕ → FullState n | ω t ∈ B}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, sampledChain_def,
      Finset.mem_Icc, Set.mem_iUnion]
    refine ⟨fun ⟨hle, hB⟩ ↦ ?_,
      fun ⟨t, ⟨_, htm⟩, hτ, hB⟩ ↦ ⟨by rw [hτ]; exact WithTop.coe_le_coe.mpr htm,
        by rwa [hτ]⟩⟩
    have h1 := add_one_le_tauSeq n k ω
    cases hτ : tauSeq n k ω with
    | top => simp [hτ] at hle
    | coe t =>
      rw [hτ] at h1 hle hB
      change ω t ∈ B at hB
      exact ⟨t, ⟨Nat.le_trans (Nat.le_add_left 1 k) (WithTop.coe_le_coe.mp h1),
        WithTop.coe_le_coe.mp hle⟩, rfl, hB⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun t ht ↦ ?_
  have htm : t ≤ m := (Finset.mem_Icc.mp ht).2
  refine ((natFiltration n).mono htm _
    ((isStoppingTime_tauSeq n k).measurableSet_eq_of_countable t)).inter
    ((natFiltration n).mono htm _ ?_)
  rw [natFiltration_def]
  exact (Filtration.adapted_piLE (X := fun _ : ℕ ↦ FullState n) t)
    (Set.to_countable B).measurableSet

private lemma lt_sigmaSample_iff {n : ℕ} (A : Set (FullState n)) (k : ℕ) (ω : ℕ → FullState n) :
    (k : WithTop ℕ) < sigmaSample A ω ↔
      ∀ j ∈ Finset.range (k + 1), sampledChain n j ω ∉ A := by
  rw [sigmaSample_def, ← not_le]
  change ¬ hittingAfter (fun r (x : ℕ → FullState n) ↦ sampledChain n r x) A 0 ω ≤
      WithTop.some k ↔ _
  rw [MeasureTheory.hittingAfter_le_iff]
  simp [Finset.mem_range]

private lemma measurableSet_lt_sigmaSample_inter_tauSeq_eq {n k t : ℕ} (A : Set (FullState n)) :
    MeasurableSet[natFiltration n t]
      ({ω : ℕ → FullState n | (k : WithTop ℕ) < sigmaSample A ω} ∩
        {ω : ℕ → FullState n | tauSeq n k ω = (t : WithTop ℕ)}) := by
  have heq :
      ({ω : ℕ → FullState n | (k : WithTop ℕ) < sigmaSample A ω} ∩
          {ω : ℕ → FullState n | tauSeq n k ω = (t : WithTop ℕ)}) =
        (⋂ j ∈ Finset.range (k + 1),
          ({ω : ℕ → FullState n | tauSeq n j ω ≤ t} ∩ sampledChain n j ⁻¹' Aᶜ)) ∩
          {ω : ℕ → FullState n | tauSeq n k ω = (t : WithTop ℕ)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_compl_iff, Finset.mem_range, lt_sigmaSample_iff]
    refine ⟨fun ⟨hσ, hτ⟩ ↦ ⟨fun j hj ↦ ?_, hτ⟩, fun ⟨hσ, hτ⟩ ↦ ⟨fun j hj ↦ (hσ j hj).2, hτ⟩⟩
    exact ⟨(tauSeq_mono (Nat.lt_succ_iff.mp hj) ω).trans (by rw [hτ]), hσ j hj⟩
  rw [heq]
  refine (Finset.measurableSet_biInter _ fun j _ ↦
    measurableSet_sampledChain_preimage_le' Aᶜ).inter ?_
  exact (isStoppingTime_tauSeq n k).measurableSet_eq_of_countable t

/-- Generic lifting of single-excursion negative drift on
$(A_{\mathrm{reach}} \cap \Omega) \setminus A$ to the conditional expectation drift inequality
Eq. (22) with respect to $\mathcal{F}^{\xi}_{\tau_k}$. -/
theorem condExp_sampledChain_drift_of_single_excursion {n : ℕ}
    (κ : Kernel (FullState n) (FullState n)) [IsMarkovKernel κ]
    {A : Set (FullState n)} {γ ε : ℝ} {k : ℕ} {α : FullState n}
    (hτ0_ae : ∀ β : FullState n,
      ∀ᵐ η ∂(TauCeti.Probability.markovChainLaw (Measure.dirac β) κ), tau0 n η ≠ ⊤)
    (hτ_ae : ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α) κ), tauSeq n k ω ≠ ⊤)
    (hY_mem_ae : ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α) κ),
      sampledChain n k ω ∈ changeSet n)
    (hreach_ae : ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α) κ),
      ∀ t : ℕ, ω t ∈ reachableSet κ)
    (hLYk_int : Integrable (fun ω : ℕ → FullState n ↦ lyapunovFun γ (sampledChain n k ω))
      (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ))
    (hLYk1_int : Integrable (fun ω : ℕ → FullState n ↦ lyapunovFun γ (sampledChain n (k + 1) ω))
      (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ))
    (hΔ_int : Integrable (fun ω : ℕ → FullState n ↦
        ((WithTop.untopD 0 (tauSeq n (k + 1) ω) : ℕ) : ℝ) -
          ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ))
      (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ))
    (hsingle_drift : ∀ β ∈ (reachableSet κ ∩ changeSet n) \ A, ∀ l₀ : Fin n,
      ∫ η in {η : ℕ → FullState n | (η 1).2 = l₀},
          (lyapunovFun γ (sampledChain n 0 η) - lyapunovFun γ β)
          ∂(TauCeti.Probability.markovChainLaw (Measure.dirac β) κ) ≤
        -ε * ∫ η in {η : ℕ → FullState n | (η 1).2 = l₀},
          ((WithTop.untopD 0 (tau0 n η) : ℕ) : ℝ)
          ∂(TauCeti.Probability.markovChainLaw (Measure.dirac β) κ)) :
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
          (isStoppingTime_tauSeq_xi n k).measurableSpace] ω := by
  have hm : (isStoppingTime_tauSeq_xi n k).measurableSpace ≤ MeasurableSpace.pi :=
    (isStoppingTime_tauSeq_xi n k).measurableSpace_le
  let fBase : (ℕ → FullState n) → ℝ := fun ω ↦
    lyapunovFun γ (sampledChain n (k + 1) ω) - lyapunovFun γ (sampledChain n k ω)
  let gBase : (ℕ → FullState n) → ℝ := fun ω ↦
    ((WithTop.untopD 0 (tauSeq n (k + 1) ω) : ℕ) : ℝ) -
      ((WithTop.untopD 0 (tauSeq n k ω) : ℕ) : ℝ)
  let indσ : (ℕ → FullState n) → ℝ := fun ω ↦
    if (k : WithTop ℕ) < sigmaSample A ω then (1 : ℝ) else 0
  let lhsFn : (ℕ → FullState n) → ℝ := fun ω ↦ fBase ω * indσ ω
  let rhsInner : (ℕ → FullState n) → ℝ := fun ω ↦ gBase ω * indσ ω
  have hσ_meas : MeasurableSet {ω : ℕ → FullState n | (k : WithTop ℕ) < sigmaSample A ω} := by
    have heq : {ω : ℕ → FullState n | (k : WithTop ℕ) < sigmaSample A ω} =
        ⋂ j ∈ Finset.range (k + 1), sampledChain n j ⁻¹' Aᶜ := by
      ext ω
      simp [lt_sigmaSample_iff]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun j _ ↦
      (measurable_sampledChain n j) (Set.to_countable Aᶜ).measurableSet
  have hindσ_meas : Measurable indσ :=
    Measurable.ite hσ_meas measurable_const measurable_const
  have hfBase_int : Integrable fBase (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ) :=
    hLYk1_int.sub hLYk_int
  have hlhs_int : Integrable lhsFn (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ) := by
    refine hfBase_int.abs.mono' ((hfBase_int.aestronglyMeasurable.mul
      hindσ_meas.aestronglyMeasurable)) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |indσ ω| ≤ 1 := by dsimp only [indσ]; split_ifs <;> norm_num
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  have hrhs_int :
      Integrable rhsInner (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ) := by
    refine hΔ_int.abs.mono' ((hΔ_int.aestronglyMeasurable.mul
      hindσ_meas.aestronglyMeasurable)) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |indσ ω| ≤ 1 := by dsimp only [indσ]; split_ifs <;> norm_num
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  have hsmul :
      (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ)[fun ω ↦ -ε * rhsInner ω |
          (isStoppingTime_tauSeq_xi n k).measurableSpace] =ᵐ[
          TauCeti.Probability.markovChainLaw (Measure.dirac α) κ]
        fun ω ↦ -ε *
          (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ)[rhsInner |
            (isStoppingTime_tauSeq_xi n k).measurableSpace] ω :=
    condExp_smul (-ε) rhsInner (isStoppingTime_tauSeq_xi n k).measurableSpace
  have htrim_le :
      (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ)[lhsFn |
          (isStoppingTime_tauSeq_xi n k).measurableSpace] ≤ᵐ[
          (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ).trim hm]
        (TauCeti.Probability.markovChainLaw (Measure.dirac α) κ)[fun ω ↦ -ε * rhsInner ω |
          (isStoppingTime_tauSeq_xi n k).measurableSpace] := by
    let P := TauCeti.Probability.markovChainLaw (Measure.dirac α) κ
    refine ae_le_of_forall_setIntegral_le
      (integrable_condExp.trim hm stronglyMeasurable_condExp)
      (integrable_condExp.trim hm stronglyMeasurable_condExp) fun s hs _ ↦ ?_
    rw [← setIntegral_trim hm stronglyMeasurable_condExp hs,
      ← setIntegral_trim hm stronglyMeasurable_condExp hs,
      setIntegral_condExp hm hlhs_int hs,
      setIntegral_condExp hm (hrhs_int.const_mul (-ε)) hs,
      integral_const_mul]
    let H₀ : Set (ℕ → FullState n) := {ω | (k : WithTop ℕ) < sigmaSample A ω}
    let H : Set (ℕ → FullState n) := s ∩ H₀
    have hs_amb : MeasurableSet s := hm s hs
    have hH_meas : MeasurableSet H := hs_amb.inter hσ_meas
    have hlhs_ind : ∀ ω, lhsFn ω = H₀.indicator fBase ω := fun ω ↦ by
      dsimp only [lhsFn, indσ, H₀]
      by_cases hω : (k : WithTop ℕ) < sigmaSample A ω <;> simp [hω]
    have hrhs_ind : ∀ ω, rhsInner ω = H₀.indicator gBase ω := fun ω ↦ by
      dsimp only [rhsInner, indσ, H₀]
      by_cases hω : (k : WithTop ℕ) < sigmaSample A ω <;> simp [hω]
    have hset_lhs : ∫ ω in s, lhsFn ω ∂P = ∫ ω in H, fBase ω ∂P := by
      simp_rw [hlhs_ind]
      rw [setIntegral_indicator hσ_meas]
    have hset_rhs : ∫ ω in s, rhsInner ω ∂P = ∫ ω in H, gBase ω ∂P := by
      simp_rw [hrhs_ind]
      rw [setIntegral_indicator hσ_meas]
    rw [hset_lhs, hset_rhs]
    let B_out : Set (FullState n) := (reachableSet κ ∩ changeSet n) \ A
    let part : ℕ × B_out × Fin n → Set (ℕ → FullState n) := fun p ↦
      H ∩ {ω | tauSeq n k ω = (p.1 : WithTop ℕ)} ∩ {ω | ω p.1 = p.2.1.1} ∩
        {ω | (ω (p.1 + 1)).2 = p.2.2}
    have hpart_meas : ∀ p, MeasurableSet (part p) := fun ⟨t, β, l₀⟩ ↦
      ((hH_meas.inter ((isStoppingTime_tauSeq n k).measurableSet_eq_of_countable t |>
        (natFiltration n).le t _)).inter
        ((measurable_pi_apply t) (measurableSet_singleton _))).inter
        ((measurable_snd.comp (measurable_pi_apply (t + 1))) (measurableSet_singleton _))
    have hpart_disj : Pairwise (fun p q ↦ Disjoint (part p) (part q)) := by
      rintro ⟨t₁, β₁, l₁⟩ ⟨t₂, β₂, l₂⟩ hne
      rw [Set.disjoint_left]
      rintro ω ⟨⟨⟨_, ht₁⟩, hβ₁⟩, hl₁⟩ ⟨⟨⟨_, ht₂⟩, hβ₂⟩, hl₂⟩
      have ht_eq : t₁ = t₂ := by
        have : (t₁ : WithTop ℕ) = (t₂ : WithTop ℕ) := ht₁.symm.trans ht₂
        exact WithTop.coe_inj.mp this
      subst ht_eq
      have hβ_eq : β₁ = β₂ := Subtype.ext (hβ₁.symm.trans hβ₂)
      have hl_eq : l₁ = l₂ := hl₁.symm.trans hl₂
      exact hne (by subst hβ_eq; subst hl_eq; rfl)
    have hU_ae : (⋃ p : ℕ × B_out × Fin n, part p) =ᵐ[P] H := by
      have hae_mem : ∀ᵐ ω ∂P,
          ω ∈ H → ω ∈ ⋃ p : ℕ × B_out × Fin n, part p := by
        filter_upwards [hτ_ae, hY_mem_ae, hreach_ae] with ω hτ hY hreach hH
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hτ
        have hYt : sampledChain n k ω = ω t := by rw [sampledChain_def, ← ht, WithTop.untopD_coe]
        have hnotA : ω t ∉ A := by
          have hk := (lt_sigmaSample_iff A k ω).mp hH.2 k
            (Finset.mem_range.mpr (Nat.lt_succ_self k))
          rwa [hYt] at hk
        have hB_mem : ω t ∈ B_out := ⟨⟨hreach t, by rwa [← hYt]⟩, hnotA⟩
        exact Set.mem_iUnion.mpr ⟨(t, ⟨ω t, hB_mem⟩, (ω (t + 1)).2), ⟨⟨⟨hH, ht.symm⟩, rfl⟩, rfl⟩⟩
      filter_upwards [hae_mem] with ω hω
      simp only [Set.mem_iUnion]
      refine ⟨fun ⟨p, hp⟩ ↦ hp.1.1.1, fun hH ↦ ?_⟩
      simpa only [Set.mem_iUnion] using hω hH
    have hsum_lhs : HasSum (fun p ↦ ∫ ω in part p, fBase ω ∂P) (∫ ω in H, fBase ω ∂P) := by
      rw [← setIntegral_congr_set hU_ae]
      exact hasSum_integral_iUnion hpart_meas hpart_disj hfBase_int.integrableOn
    have hsum_rhs : HasSum (fun p ↦ ∫ ω in part p, gBase ω ∂P) (∫ ω in H, gBase ω ∂P) := by
      rw [← setIntegral_congr_set hU_ae]
      exact hasSum_integral_iUnion hpart_meas hpart_disj hΔ_int.integrableOn
    have hsum_rhs_mul :
        HasSum (fun p ↦ -ε * ∫ ω in part p, gBase ω ∂P) (-ε * ∫ ω in H, gBase ω ∂P) :=
      hsum_rhs.mul_left (-ε)
    refine hasSum_le (fun ⟨t, ⟨β, hβ⟩, l₀⟩ ↦ ?_) hsum_lhs hsum_rhs_mul
    have hs_inter : MeasurableSet[xiFiltration n t]
        (s ∩ {ω | tauSeq n k ω = (t : WithTop ℕ)}) := by
      have heq : s ∩ {ω | tauSeq n k ω = (t : WithTop ℕ)} =
          (s ∩ {ω | tauSeq n k ω ≤ t}) ∩ {ω | tauSeq n k ω = (t : WithTop ℕ)} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [heq]
      exact (((MeasureTheory.IsStoppingTime.measurableSet
        (isStoppingTime_tauSeq_xi n k) s).mp hs).2 t).inter
        ((isStoppingTime_tauSeq_xi n k).measurableSet_eq_of_countable t)
    have hs_t : MeasurableSet[xiFiltration n t]
        ((s ∩ {ω | tauSeq n k ω = (t : WithTop ℕ)}) ∩
          ({ω | (k : WithTop ℕ) < sigmaSample A ω} ∩ {ω | tauSeq n k ω = (t : WithTop ℕ)}) ∩
          {ω | ω t = β}) := by
      refine (hs_inter.inter
        (natFiltration_le_xiFiltration n t _
          (measurableSet_lt_sigmaSample_inter_tauSeq_eq A))).inter
        (natFiltration_le_xiFiltration n t _ ?_)
      rw [natFiltration_def]
      exact (Filtration.adapted_piLE (X := fun _ : ℕ ↦ FullState n) t) (measurableSet_singleton β)
    obtain ⟨E, hE_nat, hE_eq⟩ := measurableSet_xiFiltration_inter_eq n t hs_t l₀
    let E' : Set (ℕ → FullState n) :=
      E ∩ {ω | ω t = β} ∩ {ω | tauSeq n k ω = (t : WithTop ℕ)}
    have hE'_nat : MeasurableSet[natFiltration n t] E' := by
      refine (hE_nat.inter ?_).inter ((isStoppingTime_tauSeq n k).measurableSet_eq_of_countable t)
      rw [natFiltration_def]
      exact (Filtration.adapted_piLE (X := fun _ : ℕ ↦ FullState n) t) (measurableSet_singleton β)
    let L₁ : Set (ℕ → FullState n) := {η | (η 1).2 = l₀}
    have hL₁_meas : MeasurableSet L₁ :=
      (measurable_snd.comp (measurable_pi_apply 1)) (measurableSet_singleton l₀)
    have hpart_eq : part (t, ⟨β, hβ⟩, l₀) =
        E' ∩ ((TauCeti.Probability.shift (FullState n))^[t]) ⁻¹' L₁ := by
      have hpre_L₁ : ((TauCeti.Probability.shift (FullState n))^[t]) ⁻¹' L₁ =
          {ω : ℕ → FullState n | (ω (t + 1)).2 = l₀} := by
        ext ω
        simp [L₁, TauCeti.Probability.shift_iterate_apply, Nat.add_comm]
      rw [hpre_L₁]
      ext ω
      simp only [part, H, E', Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨⟨⟨hsω, hσ⟩, htω⟩, hβω⟩, hlω⟩
        have hC : ω ∈ ((s ∩ {ω | tauSeq n k ω = (t : WithTop ℕ)}) ∩
            ({ω | (k : WithTop ℕ) < sigmaSample A ω} ∩ {ω | tauSeq n k ω = (t : WithTop ℕ)}) ∩
            {ω | ω t = β}) ∩ {ω | (ω (t + 1)).2 = l₀} :=
          ⟨⟨⟨⟨hsω, htω⟩, ⟨hσ, htω⟩⟩, hβω⟩, hlω⟩
        rw [hE_eq] at hC
        exact ⟨⟨⟨hC.1, hβω⟩, htω⟩, hlω⟩
      · rintro ⟨⟨⟨hEω, hβω⟩, htω⟩, hlω⟩
        have hC : ω ∈ E ∩ {ω | (ω (t + 1)).2 = l₀} := ⟨hEω, hlω⟩
        rw [← hE_eq] at hC
        exact ⟨⟨⟨⟨hC.1.1.1.1, hC.1.1.2.1⟩, htω⟩, hβω⟩, hlω⟩
    have hE'_pre : MeasurableSet[MeasurableSpace.comap
        (fun (x : ℕ → FullState n) (i : Fin (t + 1)) ↦ x i.1) inferInstance] E' := by
      rw [← MeasureTheory.Filtration.piLE_eq_comap_prefix (α := FullState n) t, ← natFiltration_def]
      exact hE'_nat
    obtain ⟨A₀, hA₀_meas, hE'_eq_pre⟩ := hE'_pre
    have hmap_shift :
        ((P.restrict E').map (TauCeti.Probability.shift (FullState n))^[t]) =
          P E' • TauCeti.Probability.markovChainLaw (Measure.dirac β) κ := by
      have hraw := Measure.markovChainLaw_restrict_map_shift_iterate
        (Measure.dirac α) κ t hA₀_meas
      rw [hE'_eq_pre] at hraw
      have hdirac : (P.restrict E').map (fun x : ℕ → FullState n ↦ x t) =
          P E' • Measure.dirac β := by
        have hae_β : ∀ᵐ x ∂(P.restrict E'), x t = β := by
          refine ae_restrict_of_forall_mem ((natFiltration n).le t _ hE'_nat) ?_
          intro x hx
          exact hx.1.2
        rw [Measure.map_congr hae_β, Measure.map_const, Measure.restrict_apply_univ]
      rw [hraw, hdirac, Measure.markovChainLaw_eq_comp, Measure.comp_smul,
        ← Measure.markovChainLaw_eq_comp]
    let P_β := TauCeti.Probability.markovChainLaw (Measure.dirac β) κ
    let g₁ : (ℕ → FullState n) → ℝ := fun η ↦ lyapunovFun γ (sampledChain n 0 η) - lyapunovFun γ β
    let g₂ : (ℕ → FullState n) → ℝ := fun η ↦ ((WithTop.untopD 0 (tau0 n η) : ℕ) : ℝ)
    have hg₁_meas : Measurable g₁ :=
      ((measurable_of_countable (lyapunovFun γ)).comp (measurable_sampledChain n 0)).sub
        measurable_const
    have hg₂_meas : Measurable g₂ :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_untopD_tau0 n)
    have hsh_meas : Measurable ((TauCeti.Probability.shift (FullState n))^[t]) :=
      TauCeti.Probability.measurable_shift_iterate t
    have hf₁_ae : ∀ᵐ ω ∂(P.restrict E'),
        fBase ω = g₁ ((TauCeti.Probability.shift (FullState n))^[t] ω) := by
      have hτ0_shift : ∀ᵐ ω ∂(P.restrict E'),
          tau0 n ((TauCeti.Probability.shift (FullState n))^[t] ω) ≠ ⊤ := by
        refine ae_of_ae_map (p := fun η ↦ tau0 n η ≠ ⊤) hsh_meas.aemeasurable ?_
        rw [hmap_shift, ae_iff, smul_apply, smul_eq_mul, ae_iff.mp (hτ0_ae β), mul_zero]
      have hE'_mem : ∀ᵐ ω ∂(P.restrict E'), ω ∈ E' :=
        ae_restrict_mem ((natFiltration n).le t _ hE'_nat)
      filter_upwards [hE'_mem, hτ0_shift] with ω hω hη
      obtain ⟨_, hsamp, _⟩ := tauSeq_succ_shift_eq hω.2 hη
      have hk_eq : sampledChain n k ω = β := by
        rw [sampledChain_def, hω.2]
        exact hω.1.2
      dsimp only [fBase, g₁]
      rw [hsamp, hk_eq]
    have hf₂_ae : ∀ᵐ ω ∂(P.restrict E'),
        gBase ω = g₂ ((TauCeti.Probability.shift (FullState n))^[t] ω) := by
      have hτ0_shift : ∀ᵐ ω ∂(P.restrict E'),
          tau0 n ((TauCeti.Probability.shift (FullState n))^[t] ω) ≠ ⊤ := by
        refine ae_of_ae_map (p := fun η ↦ tau0 n η ≠ ⊤) hsh_meas.aemeasurable ?_
        rw [hmap_shift, ae_iff, smul_apply, smul_eq_mul, ae_iff.mp (hτ0_ae β), mul_zero]
      have hE'_mem : ∀ᵐ ω ∂(P.restrict E'), ω ∈ E' :=
        ae_restrict_mem ((natFiltration n).le t _ hE'_nat)
      filter_upwards [hE'_mem, hτ0_shift] with ω hω hη
      exact (tauSeq_succ_shift_eq hω.2 hη).2.2
    have hf₁_eq : ∫ ω in part (t, ⟨β, hβ⟩, l₀), fBase ω ∂P =
        (P E').toReal * ∫ η in L₁, g₁ η ∂P_β := by
      rw [hpart_eq, Set.inter_comm, ← Measure.restrict_restrict (hsh_meas hL₁_meas)]
      rw [setIntegral_congr_ae (hsh_meas hL₁_meas) (hf₁_ae.mono fun _ h _ ↦ h),
        ← setIntegral_map hL₁_meas hg₁_meas.aestronglyMeasurable hsh_meas.aemeasurable,
        hmap_shift, Measure.restrict_smul, integral_smul_measure, smul_eq_mul]
    have hf₂_eq : ∫ ω in part (t, ⟨β, hβ⟩, l₀), gBase ω ∂P =
        (P E').toReal * ∫ η in L₁, g₂ η ∂P_β := by
      rw [hpart_eq, Set.inter_comm, ← Measure.restrict_restrict (hsh_meas hL₁_meas)]
      rw [setIntegral_congr_ae (hsh_meas hL₁_meas) (hf₂_ae.mono fun _ h _ ↦ h),
        ← setIntegral_map hL₁_meas hg₂_meas.aestronglyMeasurable hsh_meas.aemeasurable,
        hmap_shift, Measure.restrict_smul, integral_smul_measure, smul_eq_mul]
    rw [hf₁_eq, hf₂_eq]
    calc
      (P E').toReal * ∫ η in L₁, g₁ η ∂P_β
          ≤ (P E').toReal * (-ε * ∫ η in L₁, g₂ η ∂P_β) :=
        mul_le_mul_of_nonneg_left (hsingle_drift β hβ l₀) ENNReal.toReal_nonneg
      _ = -ε * ((P E').toReal * ∫ η in L₁, g₂ η ∂P_β) := by ring
  exact Filter.EventuallyLE.trans (ae_of_ae_trim hm htrim_le) hsmul.le

/-! ### Specialization to the PI Markov chain (Lemma 3.3) -/

private noncomputable def segLen {n : ℕ}
    (seg : Σ T : ℕ, Fin (T + 1) → FullState n) : ℕ :=
  seg.1

private noncomputable def segLast {n : ℕ}
    (seg : Σ T : ℕ, Fin (T + 1) → FullState n) : FullState n :=
  seg.2 ⟨seg.1, Nat.lt_succ_self seg.1⟩

private noncomputable def segFirstLI {n : ℕ}
    (seg : Σ T : ℕ, Fin (T + 1) → FullState n) : Fin n :=
  if h : 1 < seg.1 + 1 then (seg.2 ⟨1, h⟩).2 else (seg.2 ⟨0, Nat.zero_lt_succ seg.1⟩).2

private lemma measurable_f1_seg (n : ℕ) :
    Measurable (fun ω : ℕ → FullState n ↦
      (⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ :
        Σ T : ℕ, Fin (T + 1) → FullState n)) := by
  intro s _
  have hsing : ∀ seg : Σ T : ℕ, Fin (T + 1) → FullState n,
      MeasurableSet
        ((fun ω : ℕ → FullState n ↦
          (⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ :
            Σ T : ℕ, Fin (T + 1) → FullState n)) ⁻¹' {seg}) := by
    rintro ⟨T, wL⟩
    have hpre : (fun ω : ℕ → FullState n ↦
          (⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ :
            Σ T : ℕ, Fin (T + 1) → FullState n)) ⁻¹' {⟨T, wL⟩} =
        {ω : ℕ → FullState n | WithTop.untopD 0 (tau0 n ω) = T} ∩
          (fun ω (j : Fin (T + 1)) ↦ ω j.1) ⁻¹' {wL} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Sigma.mk.inj_iff]
      refine ⟨fun ⟨hT, hw⟩ ↦ ⟨hT, ?_⟩, fun ⟨hT, hw⟩ ↦ ⟨hT, ?_⟩⟩ <;> (subst hT; simpa using hw)
    rw [hpre]
    exact (measurable_untopD_tau0 n (measurableSet_singleton T)).inter
      ((measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1) (measurableSet_singleton wL))
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable s) fun p _ ↦ hsing p

private lemma measurable_f2_seg {n : ℕ} (α : FullState n) :
    Measurable (fun p : Fin n × ExcOmega n ↦
      (⟨piExcDelta α p.1 p.2, fun j ↦ piExcState α p.1 j.1 p.2⟩ :
        Σ T : ℕ, Fin (T + 1) → FullState n)) := by
  intro s _
  have hsing : ∀ seg : Σ T : ℕ, Fin (T + 1) → FullState n,
      MeasurableSet
        ((fun p : Fin n × ExcOmega n ↦
          (⟨piExcDelta α p.1 p.2, fun j ↦ piExcState α p.1 j.1 p.2⟩ :
            Σ T : ℕ, Fin (T + 1) → FullState n)) ⁻¹' {seg}) := by
    rintro ⟨T, wL⟩
    have hpre : (fun p : Fin n × ExcOmega n ↦
          (⟨piExcDelta α p.1 p.2, fun j ↦ piExcState α p.1 j.1 p.2⟩ :
            Σ T : ℕ, Fin (T + 1) → FullState n)) ⁻¹' {⟨T, wL⟩} =
        ⋃ l₀ : Fin n, ({l₀} : Set (Fin n)) ×ˢ
          (piExcDelta α l₀ ⁻¹' {T} ∩
            ⋂ j : Fin (T + 1), piExcState α l₀ j.1 ⁻¹' {wL j}) := by
      ext ⟨l', w⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Sigma.mk.inj_iff, Set.mem_iUnion,
        Set.mem_prod, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨hD, hw⟩
        refine ⟨l', rfl, hD, fun j ↦ ?_⟩
        subst hD
        exact congrFun (eq_of_heq hw) j
      · rintro ⟨l₀, rfl, hD, hw⟩
        refine ⟨hD, ?_⟩
        subst hD
        exact heq_of_eq (funext hw)
    rw [hpre]
    exact MeasurableSet.iUnion fun l₀ ↦ (measurableSet_singleton l₀).prod
      ((measurable_piExcDelta α l₀ (measurableSet_singleton T)).inter
        (MeasurableSet.iInter fun j ↦
          measurable_piExcState α l₀ j.1 (measurableSet_singleton (wL j))))
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable s) fun p _ ↦ hsing p

private lemma integral_stoppedExcursion_piPathLaw {n smax : ℕ} (hn : 2 ≤ n)
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax) (α : FullState n)
    (φ : (Σ T : ℕ, Fin (T + 1) → FullState n) → ℝ)
    (hφ_int : ∀ l₀ : Fin n,
      Integrable (fun w : ExcOmega n ↦
        φ ⟨piExcDelta α l₀ w, fun j ↦ piExcState α l₀ j.1 w⟩) (excLaw νA νS)) :
    Integrable (fun ω : ℕ → FullState n ↦
        φ ⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩) (piPathLaw νA νS α) ∧
      ∫ ω : ℕ → FullState n,
          φ ⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ ∂(piPathLaw νA νS α) =
        ∫ l₀ : Fin n,
          (∫ w : ExcOmega n,
            φ ⟨piExcDelta α l₀ w, fun j ↦ piExcState α l₀ j.1 w⟩ ∂(excLaw νA νS))
          ∂(liKernel α) := by
  let f1 : (ℕ → FullState n) → Σ T : ℕ, Fin (T + 1) → FullState n :=
    fun ω ↦ ⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩
  let f2 : Fin n × ExcOmega n → Σ T : ℕ, Fin (T + 1) → FullState n :=
    fun p ↦ ⟨piExcDelta α p.1 p.2, fun j ↦ piExcState α p.1 j.1 p.2⟩
  have hf1_meas : Measurable f1 := measurable_f1_seg n
  have hf2_meas : Measurable f2 := measurable_f2_seg α
  have hφ_meas : Measurable φ := measurable_of_seg φ
  have hprod_int : Integrable (fun p : Fin n × ExcOmega n ↦ φ (f2 p))
      ((liKernel α).prod (excLaw νA νS)) := by
    change Integrable (φ ∘ f2) ((liKernel α).prod (excLaw νA νS))
    rw [integrable_prod_iff (hφ_meas.comp hf2_meas).aestronglyMeasurable]
    exact ⟨Filter.Eventually.of_forall hφ_int, Integrable.of_finite⟩
  have hmap2_int : Integrable φ (((liKernel α).prod (excLaw νA νS)).map f2) :=
    (integrable_map_measure hφ_meas.aestronglyMeasurable hf2_meas.aemeasurable).mpr hprod_int
  have hmap1_int : Integrable φ ((piPathLaw νA νS α).map f1) := by
    rwa [piPathLaw_map_stoppedExcursion hn νA νS hS_supp α]
  have hint1 : Integrable (fun ω ↦ φ (f1 ω)) (piPathLaw νA νS α) :=
    (integrable_map_measure hφ_meas.aestronglyMeasurable hf1_meas.aemeasurable).mp hmap1_int
  refine ⟨hint1, ?_⟩
  calc
    ∫ ω, φ (f1 ω) ∂(piPathLaw νA νS α)
        = ∫ seg, φ seg ∂((piPathLaw νA νS α).map f1) :=
      (integral_map hf1_meas.aemeasurable hφ_meas.aestronglyMeasurable).symm
    _ = ∫ seg, φ seg ∂(((liKernel α).prod (excLaw νA νS)).map f2) := by
      rw [piPathLaw_map_stoppedExcursion hn νA νS hS_supp α]
    _ = ∫ p, φ (f2 p) ∂((liKernel α).prod (excLaw νA νS)) :=
      integral_map hf2_meas.aemeasurable hφ_meas.aestronglyMeasurable
    _ = ∫ l₀ : Fin n, (∫ w : ExcOmega n, φ (f2 (l₀, w)) ∂(excLaw νA νS)) ∂(liKernel α) :=
      integral_prod (fun p ↦ φ (f2 p)) hprod_int

/-- Single-excursion quadratic moment bound for $Y_0 = X(\tau_0)$ under the PI path law. -/
theorem piPathLaw_tau0_second_moment_le {n smax : ℕ} (hn : 2 ≤ n)
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) νA)
    (α : FullState n) :
    Integrable (fun ω : ℕ → FullState n ↦ (max (maxQueue (sampledChain n 0 ω).1) 1 : ℝ) ^ 2)
        (piPathLaw νA νS α) ∧
      ∫ ω : ℕ → FullState n, (max (maxQueue (sampledChain n 0 ω).1) 1 : ℝ) ^ 2
          ∂(piPathLaw νA νS α) ≤
        2 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) * (max (maxQueue α.1) 1 : ℝ) ^ 2 := by
  let φ : (Σ T : ℕ, Fin (T + 1) → FullState n) → ℝ := fun seg ↦
    (max (maxQueue (segLast seg).1) 1 : ℝ) ^ 2
  have hφ_int : ∀ l₀ : Fin n, Integrable (fun w : ExcOmega n ↦
      φ ⟨piExcDelta α l₀ w, fun j ↦ piExcState α l₀ j.1 w⟩) (excLaw νA νS) := fun l₀ ↦ by
    simpa [φ, segLast] using (piExc_second_moment_le hn νA νS hS_supp hA_int α l₀).1
  obtain ⟨hint, heq⟩ := integral_stoppedExcursion_piPathLaw hn νA νS hS_supp α φ hφ_int
  have hfun_eq : (fun ω : ℕ → FullState n ↦ (max (maxQueue (sampledChain n 0 ω).1) 1 : ℝ) ^ 2) =
      fun ω ↦ φ ⟨WithTop.untopD 0 (tau0 n ω), fun j ↦ ω j.1⟩ := by
    ext ω
    simp [φ, segLast, sampledChain_def]
  rw [hfun_eq]
  refine ⟨hint, heq.trans_le ?_⟩
  have hli_prob : IsProbabilityMeasure (liKernel α) := by infer_instance
  have hle_pt : ∀ l₀ : Fin n,
      (∫ w : ExcOmega n, φ ⟨piExcDelta α l₀ w, fun j ↦ piExcState α l₀ j.1 w⟩
          ∂(excLaw νA νS)) ≤
        2 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) * (max (maxQueue α.1) 1 : ℝ) ^ 2 := fun l₀ ↦ by
    simpa [φ, segLast] using (piExc_second_moment_le hn νA νS hS_supp hA_int α l₀).2
  calc
    ∫ l₀ : Fin n,
        (∫ w : ExcOmega n, φ ⟨piExcDelta α l₀ w, fun j ↦ piExcState α l₀ j.1 w⟩
          ∂(excLaw νA νS)) ∂(liKernel α)
        ≤ ∫ _ : Fin n,
          (2 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) * (max (maxQueue α.1) 1 : ℝ) ^ 2)
          ∂(liKernel α) :=
      integral_mono Integrable.of_finite (integrable_const _) hle_pt
    _ = 2 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) * (max (maxQueue α.1) 1 : ℝ) ^ 2 := by
      rw [integral_const, smul_eq_mul]
      simp [Measure.real_def]

/-- First-moment integrability and bound for $\tau_0$ under the PI path law. -/
theorem piPathLaw_tau0_integrable {n smax : ℕ} (hn : 2 ≤ n)
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (α : FullState n) :
    Integrable (fun ω : ℕ → FullState n ↦ ((WithTop.untopD 0 (tau0 n ω) : ℕ) : ℝ))
        (piPathLaw νA νS α) ∧
      ∫ ω : ℕ → FullState n, ((WithTop.untopD 0 (tau0 n ω) : ℕ) : ℝ) ∂(piPathLaw νA νS α) ≤
        (max (maxQueue α.1) 1 : ℝ) ^ 2 := by
  have hae_valid := ae_isValidPIPath_piPathLaw νA νS hS_supp α
  have hM_nn : (0 : ℝ) ≤ (max (maxQueue α.1) 1 : ℝ) := le_max_of_le_right zero_le_one
  have hM1 : (1 : ℝ) ≤ (max (maxQueue α.1) 1 : ℝ) := by
    exact_mod_cast le_max_right (maxQueue α.1) 1
  have h0_ae : ∀ᵐ ω ∂(piPathLaw νA νS α), (ω 0) = α := by
    have h0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (piFullKernel νA νS) α
    rw [← piPathLaw_def] at h0
    exact h0
  have hae_le : ∀ᵐ ω ∂(piPathLaw νA νS α),
      ((WithTop.untopD 0 (tau0 n ω) : ℕ) : ℝ) ≤ (max (maxQueue α.1) 1 : ℝ) := by
    filter_upwards [hae_valid, h0_ae] with ω hω hω0
    have h1 := untopD_tau0_le_max_maxQueue_of_isValidPIPath hn hω
    rw [hω0] at h1
    exact_mod_cast h1
  have hint : Integrable (fun ω : ℕ → FullState n ↦ ((WithTop.untopD 0 (tau0 n ω) : ℕ) : ℝ))
      (piPathLaw νA νS α) := by
    refine (integrable_const (max (maxQueue α.1) 1 : ℝ)).mono'
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        (measurable_untopD_tau0 n)).aestronglyMeasurable ?_
    filter_upwards [hae_le] with ω hω
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hω
  refine ⟨hint, ?_⟩
  have hle1 : ∫ ω : ℕ → FullState n, ((WithTop.untopD 0 (tau0 n ω) : ℕ) : ℝ) ∂(piPathLaw νA νS α) ≤
      (max (maxQueue α.1) 1 : ℝ) := by
    have hmono := integral_mono_ae hint (integrable_const _) hae_le
    simpa [Measure.real_def] using hmono
  have hM_sq : (max (maxQueue α.1) 1 : ℝ) ≤ (max (maxQueue α.1) 1 : ℝ) ^ 2 := by
    nlinarith
  exact hle1.trans hM_sq

/-- Multi-excursion quadratic moment growth bound under the PI path law $\mathbb{P}_\alpha$:
$\mathbb{E}_\alpha[(Q_M(Y_k) \vee 1)^2] \le
(2(1 + \mathbb{E}[a^2]))^{k+1}(Q_M(\alpha) \vee 1)^2$. -/
theorem piPathLaw_sampledChain_second_moment_le {n smax : ℕ} (hn : 2 ≤ n)
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) νA)
    (α : FullState n) (k : ℕ) :
    Integrable (fun ω : ℕ → FullState n ↦ (max (maxQueue (sampledChain n k ω).1) 1 : ℝ) ^ 2)
        (piPathLaw νA νS α) ∧
      ∫ ω : ℕ → FullState n, (max (maxQueue (sampledChain n k ω).1) 1 : ℝ) ^ 2
          ∂(piPathLaw νA νS α) ≤
        (2 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA)) ^ (k + 1) * (max (maxQueue α.1) 1 : ℝ) ^ 2 := by
  have hC : 0 ≤ 2 * (1 + ∫ a : ℕ, (a : ℝ) ^ 2 ∂νA) := by
    have := integral_nonneg (μ := νA) fun a : ℕ ↦ sq_nonneg (a : ℝ)
    linarith
  have hτ0_ae : ∀ β : FullState n,
      ∀ᵐ η ∂(TauCeti.Probability.markovChainLaw (Measure.dirac β) (piFullKernel νA νS)),
        tau0 n η ≠ ⊤ := fun β ↦ by
    rw [← piPathLaw_def]
    filter_upwards [ae_isValidPIPath_piPathLaw νA νS hS_supp β] with η hη
    exact tau0_ne_top_of_isValidPIPath hn hη
  have hτ_ae : ∀ m : ℕ,
      ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α) (piFullKernel νA νS)),
        tauSeq n m ω ≠ ⊤ := fun m ↦ by
    rw [← piPathLaw_def]
    filter_upwards [ae_isValidPIPath_piPathLaw νA νS hS_supp α] with ω hω
    exact tauSeq_ne_top_of_isValidPIPath hn hω m
  rw [piPathLaw_def]
  exact sampledChain_second_moment_le_of_step (piFullKernel νA νS) α hC hτ0_ae hτ_ae
    (fun β ↦ by
      rw [← piPathLaw_def]
      exact piPathLaw_tau0_second_moment_le hn νA νS hS_supp hA_int β) k

/-- Single-excursion negative drift for the PI chain starting from $\beta \in \Omega \setminus
$B(\mathcal{C})$ conditioned on $LI(1) = l_0$. -/
theorem piPathLaw_single_excursion_set_drift {n smax : ℕ} (hn : 2 ≤ n) (hsmax : 1 ≤ smax)
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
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
    {β : FullState n} (hβ_chg : β ∈ changeSet n) (hβ_out : β ∉ lyapunovBall C_set)
    (l₀ : Fin n) :
    ∫ η in {η : ℕ → FullState n | (η 1).2 = l₀},
        (lyapunovFun γ (sampledChain n 0 η) - lyapunovFun γ β) ∂(piPathLaw νA νS β) ≤
      -ε * ∫ η in {η : ℕ → FullState n | (η 1).2 = l₀},
        ((WithTop.untopD 0 (tau0 n η) : ℕ) : ℝ) ∂(piPathLaw νA νS β) := by
  let φ : (Σ T : ℕ, Fin (T + 1) → FullState n) → ℝ := fun seg ↦
    if segFirstLI seg = l₀ then lyapunovFun γ (segLast seg) - lyapunovFun γ β else 0
  let ψ : (Σ T : ℕ, Fin (T + 1) → FullState n) → ℝ := fun seg ↦
    if segFirstLI seg = l₀ then (segLen seg : ℝ) else 0
  have hφ_int : ∀ l' : Fin n, Integrable (fun w : ExcOmega n ↦
      φ ⟨piExcDelta β l' w, fun j ↦ piExcState β l' j.1 w⟩) (excLaw νA νS) := fun l' ↦ by
    have hsq := (piExc_second_moment_le hn νA νS hS_supp hA_int β l').1
    have hL : Integrable (fun w : ExcOmega n ↦
        lyapunovFun γ (piExcState β l' (piExcDelta β l' w) w) - lyapunovFun γ β)
        (excLaw νA νS) := by
      refine ((hsq.const_mul (n : ℝ)).add (integrable_const (lyapunovFun γ β))).mono'
        (((measurable_of_countable (fun x : FullState n ↦
          lyapunovFun γ x - lyapunovFun γ β)).comp
          (measurable_piExcState_piExcDelta β l')).aestronglyMeasurable)
        ?_
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_le]
      have h0 : 0 ≤ lyapunovFun γ (piExcState β l' (piExcDelta β l' w) w) :=
        lyapunovFun_nonneg γ _
      have h1 : lyapunovFun γ (piExcState β l' (piExcDelta β l' w) w) ≤
          (n : ℝ) * (max (maxQueue (piExcState β l' (piExcDelta β l' w) w).1) 1 : ℝ) ^ 2 :=
        lyapunovFun_le_mul_sq hγ0 hγ1 _
      have hβ0 : 0 ≤ lyapunovFun γ β := lyapunovFun_nonneg γ β
      simp only [Pi.add_apply]
      constructor <;> linarith
    refine hL.abs.mono' (((measurable_of_seg φ).comp
      ((measurable_f2_seg β).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
      ?_
    filter_upwards with w
    dsimp only [φ]
    rw [Real.norm_eq_abs]
    split_ifs
    · simp [segLast]
    · simp
  have hψ_int : ∀ l' : Fin n, Integrable (fun w : ExcOmega n ↦
      ψ ⟨piExcDelta β l' w, fun j ↦ piExcState β l' j.1 w⟩) (excLaw νA νS) := fun l' ↦ by
    have hdel : Integrable (fun w : ExcOmega n ↦ (piExcDelta β l' w : ℝ)) (excLaw νA νS) := by
      simpa only [Real.rpow_one] using piExcDelta_rpow_integrable hn νA νS hS_supp β l' zero_le_one
    refine hdel.mono' (((measurable_of_seg ψ).comp
      ((measurable_f2_seg β).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
      ?_
    filter_upwards with w
    dsimp only [ψ, segLen]
    split_ifs <;> simp [Nat.cast_nonneg]
  obtain ⟨_, hφ_eq⟩ := integral_stoppedExcursion_piPathLaw hn νA νS hS_supp β φ hφ_int
  obtain ⟨_, hψ_eq⟩ := integral_stoppedExcursion_piPathLaw hn νA νS hS_supp β ψ hψ_int
  have hae_valid := ae_isValidPIPath_piPathLaw νA νS hS_supp β
  have hL1_meas : MeasurableSet {η : ℕ → FullState n | (η 1).2 = l₀} :=
    (measurable_snd.comp (measurable_pi_apply 1)) (measurableSet_singleton l₀)
  have hleft_ae :
      {η : ℕ → FullState n | (η 1).2 = l₀}.indicator
          (fun η ↦ lyapunovFun γ (sampledChain n 0 η) - lyapunovFun γ β) =ᵐ[piPathLaw νA νS β]
        fun η ↦ φ ⟨WithTop.untopD 0 (tau0 n η), fun j ↦ η j.1⟩ := by
    filter_upwards [hae_valid] with η hη
    have h1 := one_le_untopD_tau0_of_isValidPIPath hn hη
    have hfirst : segFirstLI ⟨WithTop.untopD 0 (tau0 n η), fun j ↦ η j.1⟩ = (η 1).2 := by
      dsimp only [segFirstLI]
      rw [dite_eq_left (by omega)]
    have hlast : segLast ⟨WithTop.untopD 0 (tau0 n η), fun j ↦ η j.1⟩ = sampledChain n 0 η := by
      simp [segLast, sampledChain_def]
    dsimp only [φ, Set.indicator]
    rw [hfirst, hlast]
    by_cases h : (η 1).2 = l₀ <;> simp [h]
  have hright_ae :
      {η : ℕ → FullState n | (η 1).2 = l₀}.indicator
          (fun η ↦ ((WithTop.untopD 0 (tau0 n η) : ℕ) : ℝ)) =ᵐ[piPathLaw νA νS β]
        fun η ↦ ψ ⟨WithTop.untopD 0 (tau0 n η), fun j ↦ η j.1⟩ := by
    filter_upwards [hae_valid] with η hη
    have h1 := one_le_untopD_tau0_of_isValidPIPath hn hη
    have hfirst : segFirstLI ⟨WithTop.untopD 0 (tau0 n η), fun j ↦ η j.1⟩ = (η 1).2 := by
      dsimp only [segFirstLI]
      rw [dite_eq_left (by omega)]
    dsimp only [ψ, segLen, Set.indicator]
    rw [hfirst]
    by_cases h : (η 1).2 = l₀ <;> simp [h]
  have hL_set : ∫ η in {η : ℕ → FullState n | (η 1).2 = l₀},
        (lyapunovFun γ (sampledChain n 0 η) - lyapunovFun γ β) ∂(piPathLaw νA νS β) =
      ∫ η, φ ⟨WithTop.untopD 0 (tau0 n η), fun j ↦ η j.1⟩ ∂(piPathLaw νA νS β) := by
    rw [← integral_indicator hL1_meas, integral_congr_ae hleft_ae]
  have hR_set : ∫ η in {η : ℕ → FullState n | (η 1).2 = l₀},
        ((WithTop.untopD 0 (tau0 n η) : ℕ) : ℝ) ∂(piPathLaw νA νS β) =
      ∫ η, ψ ⟨WithTop.untopD 0 (tau0 n η), fun j ↦ η j.1⟩ ∂(piPathLaw νA νS β) := by
    rw [← integral_indicator hL1_meas, integral_congr_ae hright_ae]
  rw [hL_set, hR_set, hφ_eq, hψ_eq]
  have hae_exc : ∀ l' : Fin n, ∀ᵐ w ∂(excLaw νA νS), 1 ≤ piExcDelta β l' w := fun l' ↦ by
    have hpos : ∀ᵐ w ∂(excLaw νA νS), ∀ (m : ℕ) (i : Fin n), 1 ≤ (w m).2 i ∧ (w m).2 i ≤ smax := by
      refine ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun i ↦ ?_
      have hm1 : MeasurePreserving (fun w : ExcOmega n ↦ w m) (excLaw νA νS)
          (slotNoiseMeasure νA νS) :=
        ⟨measurable_pi_apply m, by
          rw [excLaw_def]; exact Measure.infinitePi_map_eval _ m⟩
      have hm2 : MeasurePreserving (fun p : ℕ × (Fin n → ℕ) ↦ p.2)
          (slotNoiseMeasure νA νS) (Measure.pi νS) := by
        rw [slotNoiseMeasure_def]; exact MeasureTheory.measurePreserving_snd
      exact ((measurePreserving_eval νS i).comp (hm2.comp hm1)).quasiMeasurePreserving.ae
        (hS_supp i)
    filter_upwards [hpos] with w hw
    exact (piExcDelta_bounds_of_pos hn β l' fun m j ↦ (hw m j).1).1
  have hinner_φ : ∀ l' : Fin n,
      ∫ w : ExcOmega n, φ ⟨piExcDelta β l' w, fun j ↦ piExcState β l' j.1 w⟩ ∂(excLaw νA νS) =
        if l' = l₀ then
          ∫ w : ExcOmega n,
            (lyapunovFun γ (piExcState β l₀ (piExcDelta β l₀ w) w) - lyapunovFun γ β)
            ∂(excLaw νA νS)
        else 0 := fun l' ↦ by
    have hcongr : (fun w : ExcOmega n ↦
        φ ⟨piExcDelta β l' w, fun j ↦ piExcState β l' j.1 w⟩) =ᵐ[excLaw νA νS]
        fun w ↦ if l' = l₀ then
          lyapunovFun γ (piExcState β l' (piExcDelta β l' w) w) - lyapunovFun γ β else 0 := by
      filter_upwards [hae_exc l'] with w hw
      have hfirst : segFirstLI ⟨piExcDelta β l' w, fun j ↦ piExcState β l' j.1 w⟩ = l' := by
        dsimp only [segFirstLI]
        rw [dite_eq_left (by omega)]
        exact snd_piExcState_of_pos β l' le_rfl w
      have hlast : segLast ⟨piExcDelta β l' w, fun j ↦ piExcState β l' j.1 w⟩ =
          piExcState β l' (piExcDelta β l' w) w := rfl
      dsimp only [φ]
      rw [hfirst, hlast]
    rw [integral_congr_ae hcongr]
    split_ifs with hl
    · subst hl; rfl
    · simp
  have hinner_ψ : ∀ l' : Fin n,
      ∫ w : ExcOmega n, ψ ⟨piExcDelta β l' w, fun j ↦ piExcState β l' j.1 w⟩ ∂(excLaw νA νS) =
        if l' = l₀ then ∫ w : ExcOmega n, (piExcDelta β l₀ w : ℝ) ∂(excLaw νA νS) else 0 :=
    fun l' ↦ by
      have hcongr : (fun w : ExcOmega n ↦
          ψ ⟨piExcDelta β l' w, fun j ↦ piExcState β l' j.1 w⟩) =ᵐ[excLaw νA νS]
          fun w ↦ if l' = l₀ then (piExcDelta β l' w : ℝ) else 0 := by
        filter_upwards [hae_exc l'] with w hw
        have hfirst : segFirstLI ⟨piExcDelta β l' w, fun j ↦ piExcState β l' j.1 w⟩ = l' := by
          dsimp only [segFirstLI]
          rw [dite_eq_left (by omega)]
          exact snd_piExcState_of_pos β l' le_rfl w
        dsimp only [ψ, segLen]
        rw [hfirst]
      rw [integral_congr_ae hcongr]
      split_ifs with hl
      · subst hl; rfl
      · simp
  simp_rw [hinner_φ, hinner_ψ]
  have heval_ind : ∀ c : ℝ,
      ∫ l' : Fin n, (if l' = l₀ then c else 0) ∂(liKernel β) =
        ((liKernel β) {l₀}).toReal * c := fun c ↦ by
    have hfun : (fun l' : Fin n ↦ if l' = l₀ then c else 0) =
        ({l₀} : Set (Fin n)).indicator fun _ ↦ c := by
      ext l'
      simp [Set.indicator]
    rw [hfun, integral_indicator (measurableSet_singleton l₀), setIntegral_const, smul_eq_mul,
      Measure.real_def]
  rw [heval_ind, heval_ind]
  by_cases hprob0 : liKernel β {l₀} = 0
  · simp [hprob0]
  · have hpos : 0 < liKernel β {l₀} := pos_iff_ne_zero.mpr hprob0
    have hl₀_zero : β.1 l₀ = 0 := by
      obtain ⟨j, hj0, _⟩ := (mem_changeSet_iff _).mp hβ_chg
      have hidle_ne : idleServers β.1 ≠ ∅ :=
        Finset.Nonempty.ne_empty ⟨j, (mem_idleServers β.1 j).mpr hj0⟩
      rw [liKernel_apply_singleton, ite_eq_right hidle_ne] at hpos
      by_cases hlmem : l₀ ∈ idleServers β.1
      · exact (mem_idleServers β.1 l₀).mp hlmem
      · simp [hlmem] at hpos
    have hdrift := piExc_single_excursion_drift hn hsmax νA νS hS_supp hA_int
      hγ0 hγ1 hε hu_gt hC_rrw_nn hC_rrw hγ_neg hu_neg hC_set_pi hβ_out hl₀_zero
    calc
      ((liKernel β) {l₀}).toReal *
          ∫ w : ExcOmega n,
            (lyapunovFun γ (piExcState β l₀ (piExcDelta β l₀ w) w) - lyapunovFun γ β)
            ∂(excLaw νA νS)
          ≤ ((liKernel β) {l₀}).toReal *
            (-ε * ∫ w : ExcOmega n, (piExcDelta β l₀ w : ℝ) ∂(excLaw νA νS)) :=
        mul_le_mul_of_nonneg_left hdrift ENNReal.toReal_nonneg
      _ = -ε * (((liKernel β) {l₀}).toReal *
            ∫ w : ExcOmega n, (piExcDelta β l₀ w : ℝ) ∂(excLaw νA νS)) := by ring

/-- Explicit-parameter form of Lemma 3.3 for the PI Markov chain under
$\lambda < \sum_{i=1}^n \mu_i$ and $n \ge 2$. -/
theorem pi_drift_at_params {n smax : ℕ} (hn : 2 ≤ n) (hsmax : 1 ≤ smax)
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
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
    (k : ℕ) {α : FullState n} (hα : α ∈ reachableSet (piFullKernel νA νS)) :
    let P := piPathLaw νA νS α
    let A := piFiniteSet νA νS C_set
    let m := (isStoppingTime_tauSeq_xi n k).measurableSpace
    P[(fun ω : ℕ → FullState n ↦
          (lyapunovFun γ (sampledChain n (k + 1) ω) - lyapunovFun γ (sampledChain n k ω)) *
            (if (k : WithTop ℕ) < sigmaSample A ω then (1 : ℝ) else 0)) | m] ≤ᵐ[P]
      fun ω ↦ -ε *
        P[(fun ω' : ℕ → FullState n ↦
            (((WithTop.untopD 0 (tauSeq n (k + 1) ω') : ℕ) : ℝ) -
              ((WithTop.untopD 0 (tauSeq n k ω') : ℕ) : ℝ)) *
              (if (k : WithTop ℕ) < sigmaSample A ω' then (1 : ℝ) else 0)) | m] ω := by
  have hτ0_ae : ∀ β : FullState n,
      ∀ᵐ η ∂(TauCeti.Probability.markovChainLaw (Measure.dirac β) (piFullKernel νA νS)),
        tau0 n η ≠ ⊤ := fun β ↦ by
    rw [← piPathLaw_def]
    filter_upwards [ae_isValidPIPath_piPathLaw νA νS hS_supp β] with η hη
    exact tau0_ne_top_of_isValidPIPath hn hη
  have hτ_ae : ∀ m : ℕ,
      ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α) (piFullKernel νA νS)),
        tauSeq n m ω ≠ ⊤ := fun m ↦ by
    rw [← piPathLaw_def]
    filter_upwards [ae_isValidPIPath_piPathLaw νA νS hS_supp α] with ω hω
    exact tauSeq_ne_top_of_isValidPIPath hn hω m
  have hY_mem_ae :
      ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α) (piFullKernel νA νS)),
        sampledChain n k ω ∈ changeSet n := by
    rw [← piPathLaw_def]
    filter_upwards [ae_isValidPIPath_piPathLaw νA νS hS_supp α] with ω hω
    exact sampledChain_mem_changeSet_of_isValidPIPath hn hω k
  have hreach_ae :
      ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac α) (piFullKernel νA νS)),
        ∀ t : ℕ, ω t ∈ reachableSet (piFullKernel νA νS) := by
    rw [← piPathLaw_def]
    exact ae_mem_reachableSet_piPathLaw νA νS hα
  have hsq_k : Integrable (fun ω : ℕ → FullState n ↦
        (max (maxQueue (sampledChain n k ω).1) 1 : ℝ) ^ 2)
      (TauCeti.Probability.markovChainLaw (Measure.dirac α) (piFullKernel νA νS)) := by
    rw [← piPathLaw_def]
    exact (piPathLaw_sampledChain_second_moment_le hn νA νS hS_supp hA_int α k).1
  have hsq_k1 : Integrable (fun ω : ℕ → FullState n ↦
        (max (maxQueue (sampledChain n (k + 1) ω).1) 1 : ℝ) ^ 2)
      (TauCeti.Probability.markovChainLaw (Measure.dirac α) (piFullKernel νA νS)) := by
    rw [← piPathLaw_def]
    exact (piPathLaw_sampledChain_second_moment_le hn νA νS hS_supp hA_int α (k + 1)).1
  have hLYk := integrable_lyapunovFun_sampledChain_of_sq hγ0 hγ1 hsq_k
  have hLYk1 := integrable_lyapunovFun_sampledChain_of_sq hγ0 hγ1 hsq_k1
  have hΔ := integrable_tauSeq_sub_of_step (piFullKernel νA νS) α (C_τ := 1) hτ0_ae hτ_ae
    (fun β ↦ by
      rw [← piPathLaw_def]
      simpa only [one_mul] using piPathLaw_tau0_integrable hn νA νS hS_supp β) k hsq_k
  have hsingle : ∀ β ∈ (reachableSet (piFullKernel νA νS) ∩ changeSet n) \ piFiniteSet νA νS C_set,
      ∀ l₀ : Fin n,
        ∫ η in {η : ℕ → FullState n | (η 1).2 = l₀},
            (lyapunovFun γ (sampledChain n 0 η) - lyapunovFun γ β)
            ∂(TauCeti.Probability.markovChainLaw (Measure.dirac β) (piFullKernel νA νS)) ≤
          -ε * ∫ η in {η : ℕ → FullState n | (η 1).2 = l₀},
            ((WithTop.untopD 0 (tau0 n η) : ℕ) : ℝ)
            ∂(TauCeti.Probability.markovChainLaw (Measure.dirac β) (piFullKernel νA νS)) := by
    rintro β ⟨⟨hβ_reach, hβ_chg⟩, hβ_notA⟩ l₀
    have hβ_out : β ∉ lyapunovBall C_set := fun hball ↦
      hβ_notA ((mem_piFiniteSet_iff _ _ _ _).mpr ⟨hβ_reach, hball⟩)
    rw [← piPathLaw_def]
    exact piPathLaw_single_excursion_set_drift hn hsmax νA νS hS_supp hA_int
      hγ0 hγ1 hε hu_gt hC_rrw_nn hC_rrw hγ_neg hu_neg hC_set_pi hβ_chg hβ_out l₀
  dsimp only
  rw [piPathLaw_def]
  exact condExp_sampledChain_drift_of_single_excursion (piFullKernel νA νS)
    hτ0_ae (hτ_ae k) hY_mem_ae hreach_ae hLYk hLYk1 hΔ hsingle

/-- **Lemma 3.3**: under $\lambda < \sum_{i=1}^n \mu_i$ and $n \ge 2$, there exist
$\gamma \in (0, 1]$, $\varepsilon > 0$, and a finite nonempty set $A \subseteq \mathcal{A}$ such
that for every $k \in \mathbb{N}$ and every $\alpha \in \mathcal{A}$ (in particular every
$\alpha \in \mathcal{A}^* \setminus A$), the sampled chain satisfies negative
$\mathcal{F}^\xi_{\tau_k}$-conditional drift outside $A$. -/
theorem pi_lem_drift {n smax : ℕ} (hn : 2 ≤ n) (hsmax : 1 ≤ smax)
    (νA : Measure ℕ) (νS : Fin n → Measure ℕ)
    [IsProbabilityMeasure νA] [∀ i, IsProbabilityMeasure (νS i)]
    (hA_zero : 0 < νA {0}) (hS_supp : ∀ i, ∀ᵐ s ∂(νS i), 1 ≤ s ∧ s ≤ smax)
    (hA_int : Integrable (fun a : ℕ ↦ (a : ℝ) ^ 2) νA)
    (hsub : lam νA < ∑ i : Fin n, mu νS i) :
    ∃ (γ ε : ℝ) (A : Set (FullState n)),
      0 < γ ∧ γ ≤ 1 ∧ 0 < ε ∧ A.Finite ∧ A.Nonempty ∧ A ⊆ reachableSet (piFullKernel νA νS) ∧
      ∀ (k : ℕ) {α : FullState n}, α ∈ reachableSet (piFullKernel νA νS) →
        let P := piPathLaw νA νS α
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
    hu_neg, hC_set_pi, _⟩ := exists_piDriftParams hn hsmax νA νS hS_supp hsub
  refine ⟨γ, ε, piFiniteSet νA νS C_set, hγ0, hγ1, hε,
    finite_piFiniteSet νA νS C_set, nonempty_piFiniteSet νA νS hA_zero hS_supp hC_set_nn.le,
    piFiniteSet_subset_reachableSet νA νS C_set, fun k α hα ↦ ?_⟩
  exact pi_drift_at_params hn hsmax νA νS hS_supp hA_int hγ0 hγ1 hε hu_gt hC_rrw_nn hC_rrw
    hγ_neg hu_neg hC_set_pi k hα

end Papers.arxiv_2103_12140

