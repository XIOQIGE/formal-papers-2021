module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Marwen Zorgui, Zhiying
   Wang, "Age of Information for Multiple-Source Multiple-Server Networks", arXiv:2106.07247
   (v1), https://arxiv.org/abs/2106.07247. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-!
# System Model and Age of Information Preliminaries

This module formalizes the network model, instantaneous Age of Information trajectories, useful
versus obsolete updates under out-of-order multi-server deliveries, and time-average versus
ensemble-average Age of Information from Section II of Alireza Javani, Marwen Zorgui, and Zhiying
Wang, *Age of Information for Multiple-Source Multiple-Server Networks* (`arXiv:2106.07247v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07247.MultiSourceNetwork`: network parameters for `m` independent sources
  sensed by `n` parallel servers with Poisson arrival rates `\lambda_j^{(i)}` and exponential
  service rates `\mu_j`.
* `Papers.arxiv_2106_07247.MultiSourceNetwork.IsHomogeneous` and
  `Papers.arxiv_2106_07247.MultiSourceNetwork.IsHeterogeneous`: classification of networks into
  homogeneous (`\lambda_j^{(i)} = \lambda^{(i)}` and `\mu_j = \mu` across servers) and
  heterogeneous networks.
* `Papers.arxiv_2106_07247.otherSourceArrivalRate` and
  `Papers.arxiv_2106_07247.trafficIntensity`: the aggregate arrival rate
  `\overline{\lambda^{(i)}} = \sum_{i' \ne i} \lambda^{(i')}` of competing sources and the server
  traffic intensity `\rho = \lambda / \mu`.
* `Papers.arxiv_2106_07247.instAoI`, `Papers.arxiv_2106_07247.updateGenTime`,
  `Papers.arxiv_2106_07247.IsUsefulUpdate`, and
  `Papers.arxiv_2106_07247.figure2_six_update_useful_trace`: instantaneous Age of Information
  `\Delta(t) = t - u(t)`, monitor generation-timestamp reception under out-of-order multi-server
  deliveries, characterization of useful versus obsolete updates, and verification of a
  six-update out-of-order reception trace.
* `Papers.arxiv_2106_07247.HasTimeAverageAoI`,
  `Papers.arxiv_2106_07247.HasEnsembleAverageAoI`, and
  `Papers.arxiv_2106_07247.hasTimeAverageAoI_of_hasEnsembleAverageAoI`: time-average and
  ensemble-average limiting Age of Information predicates and Cesàro time-average convergence.

## Source correspondence

* Section II, paragraphs 1-2 (lines 198-205, Figure 1 `model_2.pdf`): `MultiSourceNetwork`,
  `MultiSourceNetwork.IsPositiveRates`, `MultiSourceNetwork.IsHomogeneous`,
  `MultiSourceNetwork.IsHeterogeneous`, `mkHomogeneousNetwork`, `otherSourceArrivalRate`,
  `trafficIntensity`.
* Section II, paragraphs 3-5 (lines 207-231, Figure 2 `AoI.eps.png`): `instAoI`,
  `hasDerivAt_instAoI_const`, `instAoI_add_of_const`, `updateGenTime`, `IsUsefulUpdate`,
  `instAoI_updateGenTime_lt_iff_isUsefulUpdate`,
  `instAoI_updateGenTime_eq_of_not_isUsefulUpdate`, `figure2_six_update_useful_trace`,
  `HasTimeAverageAoI`, `HasEnsembleAverageAoI`, `hasTimeAverageAoI_of_hasEnsembleAverageAoI`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Filter Topology MeasureTheory

namespace Papers.arxiv_2106_07247

/-! ### Multi-Source Multi-Server Network Model -/

/-- A multiple-sensing status update network with `m` independent information sources and `n`
independent servers transmitting updates to a common monitor under last-come-first-serve (LCFS)
with preemption in service. Server `j` collects updates from source `i` according to a Poisson
process of rate `arrivalRate i j` (`\lambda_j^{(i)}`) and serves updates with exponentially
distributed service times of mean `1 / serviceRate j` (rate `\mu_j`). -/
@[ext]
structure MultiSourceNetwork (m n : ℕ) where
  /-- Poisson arrival rate `\lambda_j^{(i)}` of updates from source `i` at server `j`. -/
  arrivalRate : Fin m → Fin n → ℝ
  /-- Exponential service rate `\mu_j` of server `j`. -/
  serviceRate : Fin n → ℝ

namespace MultiSourceNetwork

variable {m n : ℕ}

/-- A network has strictly positive arrival and service rates when `\lambda_j^{(i)} > 0` for all
sources `i` and servers `j`, and `\mu_j > 0` for all servers `j`. -/
def IsPositiveRates (net : MultiSourceNetwork m n) : Prop :=
  (∀ i j, 0 < net.arrivalRate i j) ∧ (∀ j, 0 < net.serviceRate j)

@[simp]
theorem isPositiveRates_def (net : MultiSourceNetwork m n) :
    net.IsPositiveRates ↔ (∀ i j, 0 < net.arrivalRate i j) ∧ (∀ j, 0 < net.serviceRate j) :=
  Iff.rfl

/-- Total Poisson arrival rate `\sum_{i=1}^m \lambda_j^{(i)}` across all sources at server `j`. -/
def serverTotalArrivalRate (net : MultiSourceNetwork m n) (j : Fin n) : ℝ :=
  ∑ i : Fin m, net.arrivalRate i j

@[simp]
theorem serverTotalArrivalRate_apply (net : MultiSourceNetwork m n) (j : Fin n) :
    net.serverTotalArrivalRate j = ∑ i : Fin m, net.arrivalRate i j := by
  unfold serverTotalArrivalRate; rfl

/-- Total Poisson arrival rate `\sum_{j=1}^n \lambda_j^{(i)}` of source `i` across all servers. -/
def sourceTotalArrivalRate (net : MultiSourceNetwork m n) (i : Fin m) : ℝ :=
  ∑ j : Fin n, net.arrivalRate i j

@[simp]
theorem sourceTotalArrivalRate_apply (net : MultiSourceNetwork m n) (i : Fin m) :
    net.sourceTotalArrivalRate i = ∑ j : Fin n, net.arrivalRate i j := by
  unfold sourceTotalArrivalRate; rfl

/-- A multi-source multi-server network is homogeneous if for each source `i` the arrival rate
`\lambda_j^{(i)} = \lambda^{(i)}` is independent of the server `j`, and all servers share a common
service rate `\mu_j = \mu`. -/
def IsHomogeneous (net : MultiSourceNetwork m n) : Prop :=
  ∃ (lam : Fin m → ℝ) (μ : ℝ),
    (∀ i j, net.arrivalRate i j = lam i) ∧ (∀ j, net.serviceRate j = μ)

@[simp]
theorem isHomogeneous_def (net : MultiSourceNetwork m n) :
    net.IsHomogeneous ↔
      ∃ (lam : Fin m → ℝ) (μ : ℝ),
        (∀ i j, net.arrivalRate i j = lam i) ∧ (∀ j, net.serviceRate j = μ) :=
  Iff.rfl

/-- A multi-source multi-server network is heterogeneous if it is not homogeneous. -/
def IsHeterogeneous (net : MultiSourceNetwork m n) : Prop :=
  ¬ net.IsHomogeneous

@[simp]
theorem isHeterogeneous_def (net : MultiSourceNetwork m n) :
    net.IsHeterogeneous ↔ ¬ net.IsHomogeneous :=
  Iff.rfl

theorem isHomogeneous_or_isHeterogeneous (net : MultiSourceNetwork m n) :
    net.IsHomogeneous ∨ net.IsHeterogeneous :=
  em net.IsHomogeneous

end MultiSourceNetwork

/-- Construct a homogeneous `m`-source `n`-server network with per-source arrival rates
`\lambda : \mathrm{Fin}\ m \to \mathbb{R}` at every server and common server service rate `\mu`. -/
def mkHomogeneousNetwork (m n : ℕ) (lam : Fin m → ℝ) (μ : ℝ) : MultiSourceNetwork m n where
  arrivalRate i _ := lam i
  serviceRate _ := μ

@[simp]
theorem mkHomogeneousNetwork_arrivalRate (m n : ℕ) (lam : Fin m → ℝ) (μ : ℝ)
    (i : Fin m) (j : Fin n) :
    (mkHomogeneousNetwork m n lam μ).arrivalRate i j = lam i := by
  unfold mkHomogeneousNetwork; rfl

@[simp]
theorem mkHomogeneousNetwork_serviceRate (m n : ℕ) (lam : Fin m → ℝ) (μ : ℝ) (j : Fin n) :
    (mkHomogeneousNetwork m n lam μ).serviceRate j = μ := by
  unfold mkHomogeneousNetwork; rfl

theorem isHomogeneous_mkHomogeneousNetwork (m n : ℕ) (lam : Fin m → ℝ) (μ : ℝ) :
    (mkHomogeneousNetwork m n lam μ).IsHomogeneous :=
  ⟨lam, μ, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

theorem isPositiveRates_mkHomogeneousNetwork {m n : ℕ} {lam : Fin m → ℝ} {μ : ℝ}
    (hlam : ∀ i, 0 < lam i) (hμ : 0 < μ) :
    (mkHomogeneousNetwork m n lam μ).IsPositiveRates :=
  ⟨fun i _ ↦ hlam i, fun _ ↦ hμ⟩

theorem serverTotalArrivalRate_mkHomogeneousNetwork (m n : ℕ) (lam : Fin m → ℝ) (μ : ℝ)
    (j : Fin n) :
    (mkHomogeneousNetwork m n lam μ).serverTotalArrivalRate j = ∑ i : Fin m, lam i := by
  simp [MultiSourceNetwork.serverTotalArrivalRate]

theorem sourceTotalArrivalRate_mkHomogeneousNetwork (m n : ℕ) (lam : Fin m → ℝ) (μ : ℝ)
    (i : Fin m) :
    (mkHomogeneousNetwork m n lam μ).sourceTotalArrivalRate i = (n : ℝ) * lam i := by
  simp [MultiSourceNetwork.sourceTotalArrivalRate]

/-- Aggregate arrival rate `\overline{\lambda^{(i)}} = \sum_{i' \ne i} \lambda^{(i')}` of all
information sources other than source `i` at a server in a homogeneous network. -/
def otherSourceArrivalRate {m : ℕ} (lam : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ i' ∈ Finset.univ.erase i, lam i'

@[simp]
theorem otherSourceArrivalRate_def {m : ℕ} (lam : Fin m → ℝ) (i : Fin m) :
    otherSourceArrivalRate lam i = ∑ i' ∈ Finset.univ.erase i, lam i' := by
  unfold otherSourceArrivalRate; rfl

/-- The sum of the arrival rate of source `i` and the aggregate arrival rate of all other sources
equals the total arrival rate across all `m` sources. -/
theorem otherSourceArrivalRate_add_self {m : ℕ} (lam : Fin m → ℝ) (i : Fin m) :
    otherSourceArrivalRate lam i + lam i = ∑ i' : Fin m, lam i' :=
  Finset.sum_erase_add Finset.univ lam (Finset.mem_univ i)

theorem otherSourceArrivalRate_eq_sum_sub {m : ℕ} (lam : Fin m → ℝ) (i : Fin m) :
    otherSourceArrivalRate lam i = (∑ i' : Fin m, lam i') - lam i := by
  linarith [otherSourceArrivalRate_add_self lam i]

theorem otherSourceArrivalRate_nonneg {m : ℕ} {lam : Fin m → ℝ}
    (hlam : ∀ i', 0 ≤ lam i') (i : Fin m) :
    0 ≤ otherSourceArrivalRate lam i :=
  Finset.sum_nonneg fun i' _ ↦ hlam i'

theorem otherSourceArrivalRate_pos {m : ℕ} (hm : 2 ≤ m) {lam : Fin m → ℝ}
    (hlam : ∀ i', 0 < lam i') (i : Fin m) :
    0 < otherSourceArrivalRate lam i := by
  have hcard : 0 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
  rcases Finset.card_pos.mp hcard with ⟨j, hj⟩
  exact Finset.sum_pos (fun k _ ↦ hlam k) ⟨j, hj⟩

theorem otherSourceArrivalRate_subsingleton {m : ℕ} [Subsingleton (Fin m)]
    (lam : Fin m → ℝ) (i : Fin m) :
    otherSourceArrivalRate lam i = 0 :=
  Finset.sum_eq_zero fun j hj ↦
    False.elim ((Finset.mem_erase.mp hj).1 (Subsingleton.elim j i))

/-- Traffic intensity (load ratio) `\rho = \lambda / \mu` for arrival rate `\lambda` and service
rate `\mu`. -/
noncomputable def trafficIntensity (lam μ : ℝ) : ℝ :=
  lam / μ

@[simp]
theorem trafficIntensity_def (lam μ : ℝ) :
    trafficIntensity lam μ = lam / μ := by
  unfold trafficIntensity; rfl

theorem trafficIntensity_pos {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    0 < trafficIntensity lam μ :=
  div_pos hlam hμ

theorem trafficIntensity_mul_serviceRate {lam μ : ℝ} (hμ : μ ≠ 0) :
    trafficIntensity lam μ * μ = lam :=
  div_mul_cancel₀ lam hμ

/-! ### Instantaneous Age of Information and Useful Updates -/

/-- Instantaneous Age of Information `\Delta(t) = t - u(t)` at time `t`, where `u(t)` is the
generation time of the freshest status update received at the monitor up to time `t`. -/
def instAoI (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  t - u t

@[simp]
theorem instAoI_apply (u : ℝ → ℝ) (t : ℝ) :
    instAoI u t = t - u t := by
  unfold instAoI; rfl

/-- Between update deliveries, when the freshest received update has constant generation timestamp
`u_0`, the Age of Information increases linearly at unit rate `\Delta'(t) = 1`. -/
theorem hasDerivAt_instAoI_const (u₀ t : ℝ) :
    HasDerivAt (instAoI (fun _ ↦ u₀)) 1 t := by
  unfold instAoI
  exact (hasDerivAt_id t).sub_const u₀

@[simp]
theorem deriv_instAoI_const (u₀ t : ℝ) :
    deriv (instAoI (fun _ ↦ u₀)) t = 1 :=
  (hasDerivAt_instAoI_const u₀ t).deriv

/-- Over any transition-free time increment `s`, the Age of Information with constant generation
timestamp `u_0` grows by `s`. -/
theorem instAoI_add_of_const (u₀ t s : ℝ) :
    instAoI (fun _ ↦ u₀) (t + s) = instAoI (fun _ ↦ u₀) t + s := by
  simp only [instAoI]; ring

theorem instAoI_nonneg {u : ℝ → ℝ} {t : ℝ} (hut : u t ≤ t) :
    0 ≤ instAoI u t :=
  sub_nonneg.mpr hut

/-- When the monitor currently holds an update generated at time `u_{\mathrm{prev}}` and receives
an update generated at time `t_{\mathrm{gen}}` (possibly out of order from a parallel server), it
retains whichever update has the larger generation timestamp `\max(u_{\mathrm{prev}},
t_{\mathrm{gen}})`. -/
def updateGenTime (u_prev t_gen : ℝ) : ℝ :=
  max u_prev t_gen

@[simp]
theorem updateGenTime_def (u_prev t_gen : ℝ) :
    updateGenTime u_prev t_gen = max u_prev t_gen := by
  unfold updateGenTime; rfl

/-- A delivered status update with generation timestamp `t_{\mathrm{gen}}` is *useful* relative to
the monitor's current generation timestamp `u_{\mathrm{prev}}` if it is strictly fresher
(`u_{\mathrm{prev}} < t_{\mathrm{gen}}`). -/
def IsUsefulUpdate (u_prev t_gen : ℝ) : Prop :=
  u_prev < t_gen

@[simp]
theorem isUsefulUpdate_iff (u_prev t_gen : ℝ) :
    IsUsefulUpdate u_prev t_gen ↔ u_prev < t_gen :=
  Iff.rfl

noncomputable instance instDecidableIsUsefulUpdate (u_prev t_gen : ℝ) :
    Decidable (IsUsefulUpdate u_prev t_gen) :=
  Classical.propDecidable (IsUsefulUpdate u_prev t_gen)

theorem updateGenTime_eq_right_of_isUsefulUpdate {u_prev t_gen : ℝ}
    (h : IsUsefulUpdate u_prev t_gen) :
    updateGenTime u_prev t_gen = t_gen :=
  max_eq_right (le_of_lt h)

theorem updateGenTime_eq_left_of_not_isUsefulUpdate {u_prev t_gen : ℝ}
    (h : ¬ IsUsefulUpdate u_prev t_gen) :
    updateGenTime u_prev t_gen = u_prev :=
  max_eq_left (not_lt.mp h)

/-- Receiving an update at time `T` never increases the instantaneous Age of Information at the
monitor. -/
theorem instAoI_updateGenTime_le (u_prev t_gen T : ℝ) :
    instAoI (fun _ ↦ updateGenTime u_prev t_gen) T ≤ instAoI (fun _ ↦ u_prev) T := by
  simp only [instAoI, updateGenTime]; linarith [le_max_left u_prev t_gen]

/-- An arriving update strictly decreases the Age of Information at receipt time `T` if and only if
it is a useful update (`u_{\mathrm{prev}} < t_{\mathrm{gen}}`). -/
theorem instAoI_updateGenTime_lt_iff_isUsefulUpdate (u_prev t_gen T : ℝ) :
    instAoI (fun _ ↦ updateGenTime u_prev t_gen) T < instAoI (fun _ ↦ u_prev) T ↔
      IsUsefulUpdate u_prev t_gen := by
  simp only [instAoI, updateGenTime, IsUsefulUpdate]
  constructor
  · intro h
    have hmax : u_prev < max u_prev t_gen := by linarith
    rcases max_choice u_prev t_gen with h1 | h2
    · rw [h1] at hmax; exact False.elim (lt_irrefl u_prev hmax)
    · rwa [h2] at hmax
  · intro h; rw [max_eq_right (le_of_lt h)]; linarith

/-- An obsolete arriving update (`\neg \mathrm{IsUsefulUpdate}\ u_{\mathrm{prev}}\
t_{\mathrm{gen}}`) leaves the monitor's Age of Information unchanged upon arrival. -/
theorem instAoI_updateGenTime_eq_of_not_isUsefulUpdate {u_prev t_gen : ℝ} (T : ℝ)
    (h : ¬ IsUsefulUpdate u_prev t_gen) :
    instAoI (fun _ ↦ updateGenTime u_prev t_gen) T = instAoI (fun _ ↦ u_prev) T := by
  simp only [instAoI, updateGenTime_eq_left_of_not_isUsefulUpdate h]

/-- For six status updates generated at strictly increasing times
`u_0 < t_1 < t_2 < t_3 < t_4 < t_5 < t_6` and received out of order at the monitor in the
sequence `1, 3, 4, 2, 6, 5` starting from initial monitor timestamp `u_0`, updates `1, 3, 4, 6`
are useful and advance the monitor timestamp to `t_1, t_3, t_4, t_6`, whereas updates `2` and `5`
are obsolete upon receipt and leave the monitor timestamp at `t_4` and `t_6`, respectively. -/
theorem figure2_six_update_useful_trace
    {u₀ t₁ t₂ t₃ t₄ t₅ t₆ : ℝ}
    (h01 : u₀ < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (h34 : t₃ < t₄) (h45 : t₄ < t₅) (h56 : t₅ < t₆) :
    let u₁ := updateGenTime u₀ t₁
    let u₃ := updateGenTime u₁ t₃
    let u₄ := updateGenTime u₃ t₄
    let u₂ := updateGenTime u₄ t₂
    let u₆ := updateGenTime u₂ t₆
    let u₅ := updateGenTime u₆ t₅
    IsUsefulUpdate u₀ t₁ ∧ u₁ = t₁ ∧
    IsUsefulUpdate u₁ t₃ ∧ u₃ = t₃ ∧
    IsUsefulUpdate u₃ t₄ ∧ u₄ = t₄ ∧
    ¬ IsUsefulUpdate u₄ t₂ ∧ u₂ = t₄ ∧
    IsUsefulUpdate u₂ t₆ ∧ u₆ = t₆ ∧
    ¬ IsUsefulUpdate u₆ t₅ ∧ u₅ = t₆ := by
  dsimp only
  have hu1 : updateGenTime u₀ t₁ = t₁ := max_eq_right (le_of_lt h01)
  have h13 : t₁ < t₃ := lt_trans h12 h23
  have hu3 : updateGenTime (updateGenTime u₀ t₁) t₃ = t₃ := by
    rw [hu1]; exact max_eq_right (le_of_lt h13)
  have hu4 : updateGenTime (updateGenTime (updateGenTime u₀ t₁) t₃) t₄ = t₄ := by
    rw [hu3]; exact max_eq_right (le_of_lt h34)
  have h24 : t₂ < t₄ := lt_trans h23 h34
  have hu2 :
      updateGenTime (updateGenTime (updateGenTime (updateGenTime u₀ t₁) t₃) t₄) t₂ = t₄ := by
    rw [hu4]; exact max_eq_left (le_of_lt h24)
  have h46 : t₄ < t₆ := lt_trans h45 h56
  have hu6 :
      updateGenTime
        (updateGenTime (updateGenTime (updateGenTime (updateGenTime u₀ t₁) t₃) t₄) t₂) t₆ =
        t₆ := by
    rw [hu2]; exact max_eq_right (le_of_lt h46)
  have hu5 :
      updateGenTime
        (updateGenTime
          (updateGenTime (updateGenTime (updateGenTime (updateGenTime u₀ t₁) t₃) t₄) t₂) t₆)
        t₅ = t₆ := by
    rw [hu6]; exact max_eq_left (le_of_lt h56)
  refine ⟨h01, hu1, ?_, hu3, ?_, hu4, ?_, hu2, ?_, hu6, ?_, hu5⟩
  · rw [hu1]; exact h13
  · rw [hu3]; exact h34
  · rw [hu4, isUsefulUpdate_iff]; exact not_lt.mpr (le_of_lt h24)
  · rw [hu2]; exact h46
  · rw [hu6, isUsefulUpdate_iff]; exact not_lt.mpr (le_of_lt h56)

/-! ### Time-Average and Ensemble-Average Age of Information -/

/-- An age process `\Delta : \mathbb{R} \to \mathbb{R}` has time-average Age of Information
`\Delta_{\mathrm{avg}}` if `\lim_{T \to \infty} \frac{1}{T} \int_0^T \Delta(t)\,dt =
\Delta_{\mathrm{avg}}`. -/
def HasTimeAverageAoI (Δ : ℝ → ℝ) (Δ_avg : ℝ) : Prop :=
  Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, Δ t) atTop (nhds Δ_avg)

@[simp]
theorem hasTimeAverageAoI_def (Δ : ℝ → ℝ) (Δ_avg : ℝ) :
    HasTimeAverageAoI Δ Δ_avg ↔
      Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, Δ t) atTop (nhds Δ_avg) :=
  Iff.rfl

/-- An expected age trajectory `\mathbb{E}[\Delta(t)]` has ensemble-average Age of Information
`\Delta_{\mathrm{avg}}` if `\lim_{t \to \infty} \mathbb{E}[\Delta(t)] = \Delta_{\mathrm{avg}}`. -/
def HasEnsembleAverageAoI (EΔ : ℝ → ℝ) (Δ_avg : ℝ) : Prop :=
  Tendsto EΔ atTop (nhds Δ_avg)

@[simp]
theorem hasEnsembleAverageAoI_def (EΔ : ℝ → ℝ) (Δ_avg : ℝ) :
    HasEnsembleAverageAoI EΔ Δ_avg ↔ Tendsto EΔ atTop (nhds Δ_avg) :=
  Iff.rfl

theorem HasTimeAverageAoI.unique {Δ : ℝ → ℝ} {a b : ℝ}
    (ha : HasTimeAverageAoI Δ a) (hb : HasTimeAverageAoI Δ b) :
    a = b :=
  tendsto_nhds_unique ha hb

theorem HasEnsembleAverageAoI.unique {EΔ : ℝ → ℝ} {a b : ℝ}
    (ha : HasEnsembleAverageAoI EΔ a) (hb : HasEnsembleAverageAoI EΔ b) :
    a = b :=
  tendsto_nhds_unique ha hb

/-- A stationary process with constant expected age `c` has ensemble-average AoI equal to `c`. -/
theorem hasEnsembleAverageAoI_const (c : ℝ) :
    HasEnsembleAverageAoI (fun _ ↦ c) c :=
  tendsto_const_nhds

/-- A stationary process with constant age `c` has time-average AoI equal to `c`. -/
theorem hasTimeAverageAoI_const (c : ℝ) :
    HasTimeAverageAoI (fun _ ↦ c) c := by
  unfold HasTimeAverageAoI
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with T hT
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hT, one_mul]

/-- Cesàro time-average convergence: if a continuous age trajectory `EΔ` converges as `t \to \infty`
to `\Delta_{\mathrm{avg}}` (`HasEnsembleAverageAoI EΔ Δ_avg`), then its time-average over `[0, T]`
also converges to `\Delta_{\mathrm{avg}}` (`HasTimeAverageAoI EΔ Δ_avg`). -/
theorem hasTimeAverageAoI_of_hasEnsembleAverageAoI {EΔ : ℝ → ℝ} {Δ_avg : ℝ}
    (hcont : Continuous EΔ) (hlim : HasEnsembleAverageAoI EΔ Δ_avg) :
    HasTimeAverageAoI EΔ Δ_avg := by
  rw [hasTimeAverageAoI_def, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim (ε / 2) hε2)
  let M : ℝ := max 0 M₀
  have hM_nonneg : 0 ≤ M := le_max_left 0 M₀
  have htail : ∀ t : ℝ, M ≤ t → ‖EΔ t - Δ_avg‖ ≤ ε / 2 := fun t ht ↦
    le_of_lt (by simpa [Real.dist_eq] using hM₀ t (le_trans (le_max_right 0 M₀) ht))
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ EΔ t - Δ_avg) volume a b := fun a b ↦
    (hcont.sub continuous_const).intervalIntegrable a b
  let C : ℝ := ‖∫ t in (0 : ℝ)..M, (EΔ t - Δ_avg)‖
  filter_upwards [eventually_gt_atTop (max M (2 * C / ε + 1))] with T hT
  have hTM : M < T := lt_of_le_of_lt (le_max_left _ _) hT
  have hT_gt : 2 * C / ε + 1 < T := lt_of_le_of_lt (le_max_right _ _) hT
  have hT_pos : 0 < T := lt_of_le_of_lt hM_nonneg hTM
  have hdiff : T⁻¹ * (∫ t in (0 : ℝ)..T, EΔ t) - Δ_avg =
      T⁻¹ * ∫ t in (0 : ℝ)..T, (EΔ t - Δ_avg) := by
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 T)
      (continuous_const.intervalIntegrable 0 T)]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [ne_of_gt hT_pos]
  have hsplit : (∫ t in (0 : ℝ)..T, (EΔ t - Δ_avg)) =
      (∫ t in (0 : ℝ)..M, (EΔ t - Δ_avg)) + ∫ t in M..T, (EΔ t - Δ_avg) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint 0 M) (hint M T)).symm
  have hboundM : ‖∫ t in M..T, (EΔ t - Δ_avg)‖ ≤ ε / 2 * |T - M| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
      rw [Set.uIoc_of_le (le_of_lt hTM)] at ht
      exact htail t (le_of_lt ht.1)
  rw [abs_of_pos (sub_pos.mpr hTM)] at hboundM
  rw [Real.dist_eq, ← Real.norm_eq_abs, hdiff, hsplit, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hT_pos))]
  have htri : ‖(∫ t in (0 : ℝ)..M, (EΔ t - Δ_avg)) + ∫ t in M..T, (EΔ t - Δ_avg)‖ ≤
      C + ε / 2 * T := by
    calc
      ‖(∫ t in (0 : ℝ)..M, (EΔ t - Δ_avg)) + ∫ t in M..T, (EΔ t - Δ_avg)‖
        ≤ C + ‖∫ t in M..T, (EΔ t - Δ_avg)‖ := norm_add_le _ _
      _ ≤ C + ε / 2 * (T - M) := add_le_add_right hboundM C
      _ ≤ C + ε / 2 * T := by nlinarith
  have hC_lt : C < ε / 2 * T := by
    have : 2 * C < ε * (T - 1) := by
      have := (div_lt_iff₀ hε).mp (by linarith : 2 * C / ε < T - 1)
      linarith
    linarith
  have hmul : T⁻¹ * ‖(∫ t in (0 : ℝ)..M, (EΔ t - Δ_avg)) + ∫ t in M..T, (EΔ t - Δ_avg)‖ ≤
      T⁻¹ * (C + ε / 2 * T) :=
    mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (le_of_lt hT_pos))
  have hlt_eps : T⁻¹ * (C + ε / 2 * T) < ε := by
    rw [inv_mul_lt_iff₀ hT_pos]; linarith
  exact lt_of_le_of_lt hmul hlt_eps

end Papers.arxiv_2106_07247

end
