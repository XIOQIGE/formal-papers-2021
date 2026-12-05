module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Zhang, Shamik Sarkar, Arupjyoti
   Bhuyan, Sneha Kumar Kasera, Mingyue Ji, "A Q-Learning-based Approach for Distributed Beam
   Scheduling in mmWave Networks", arXiv:2110.08704 (v1), https://arxiv.org/abs/2110.08704.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Nakagami.Moments

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# System Model, Channel Gains, Payoff Functions, and Geometry for mmWave Beam Scheduling

This module formalizes under standard Lean axioms the cellular system model, time-frame
hierarchy, keyhole directional antenna pattern, signal-to-interference-plus-noise ratio (SINR),
Nakagami-m small-scale fading law, throughput-minus-power payoff functions, and three-dimensional
site-to-user Euclidean geometry and thermal noise calibration for distributed millimeter-wave
(mmWave) beam scheduling and power allocation across non-cooperative base stations.

## Main declarations

* `Papers.arxiv_2110_08704.associatedUEs` and `Papers.arxiv_2110_08704.IsBlockSchedule`:
  exogenous base-station-to-user association fibers $\mathcal{K}_i$, partition identities
  (`disjoint_associatedUEs`, `biUnion_associatedUEs_eq_univ`, `sum_card_associatedUEs`,
  `forall_associatedUEs_nonempty_iff`, `card_bs_le_card_ue_of_surjective`,
  `card_associatedUEs_eq_div_of_const`), single-user block scheduling, and peak transmit-power
  reduction (`sum_associatedUEs_le_iff_of_isBlockSchedule`).
* `Papers.arxiv_2110_08704.blockDuration` and `Papers.arxiv_2110_08704.frameDuration`:
  frame/block/slot duration hierarchy $T_b = N_b T_s$ and $T_f = N_f N_b T_s$.
* `Papers.arxiv_2110_08704.keyholeGain`, `Papers.arxiv_2110_08704.totalRadiationGain`,
  `Papers.arxiv_2110_08704.msrDB`, `Papers.arxiv_2110_08704.sideLobeGainFromMSR`, and
  `Papers.arxiv_2110_08704.mainLobeGainFromMSR`: piecewise-constant keyhole radiation pattern,
  Lebesgue angular energy conservation `setIntegral_keyholeGain_Icc` over $[-180^\circ, 180^\circ]$,
  main-to-side-lobe ratio in decibels, exact parameter inversion (`totalRadiationGain_fromMSR`,
  `msrDB_fromMSR`), omnidirectional specialization, and strict monotonicity in MSR.
* `Papers.arxiv_2110_08704.linkChannelGain`, `Papers.arxiv_2110_08704.interCellInterference`,
  `Papers.arxiv_2110_08704.ueSINR`, and `Papers.arxiv_2110_08704.equivChannelGain`:
  composite directional path-loss link gain, inter-cell interference $I_{j,i}$, downlink SINR, and
  equivalent channel gain $g_{j,i}$ with own-power independence under `Function.update`.
* `Papers.arxiv_2110_08704.nakagamiPDFReal_eq_paper_formula`,
  `Papers.arxiv_2110_08704.setIntegral_nakagamiPDFReal_Ici_zero`,
  `Papers.arxiv_2110_08704.secondMoment_nakagamiMeasure_eq`,
  `Papers.arxiv_2110_08704.fourthMoment_nakagamiMeasure_eq`,
  `Papers.arxiv_2110_08704.variance_sq_nakagamiMeasure_eq`, and
  `Papers.arxiv_2110_08704.nakagami_shape_eq_sq_secondMoment_div_variance_sq`:
  density normalization and the moment identities $\mathbb{E}[h^2] = \Omega$,
  $\mathbb{E}[h^4] = \Omega^2 (\mu + 1) / \mu$, $\mathrm{Var}(h^2) = \Omega^2 / \mu$, and
  $\mathbb{E}[h^2]^2 / \mathrm{Var}(h^2) = \mu$ for `TauCeti.Probability.nakagamiMeasure`.
* `Papers.arxiv_2110_08704.bsPayoff`, `Papers.arxiv_2110_08704.networkPayoff`,
  `Papers.arxiv_2110_08704.avgBSPayoff`, and `Papers.arxiv_2110_08704.avgNetworkPayoff`:
  instantaneous per-BS and network payoffs, finite-horizon time averages, and unique boundary
  maximizers when $\alpha_i = 0$ (`isUniqueMaxOn_bsPayoff_zero_of_alpha_eq_zero`) or $\beta_i = 0$
  (`isUniqueMaxOn_bsPayoff_pMax_of_beta_eq_zero`).
* `Papers.arxiv_2110_08704.bsPos3D`, `Papers.arxiv_2110_08704.uePos3D`, and
  `Papers.arxiv_2110_08704.thermalNoiseDBm`: three-dimensional Euclidean antenna embeddings
  satisfying $d_{j,i} = \sqrt{l^2 + \bar{d}_{j,i}^2}$ (`dist_bsPos3D_uePos3D`) and receiver
  thermal noise calibration in dBm and linear Watts (`rpow_thermalNoiseDBm_sub_thirty_div_ten`).

## Source correspondence

* `arXiv:2110.08704v1`, Section II-A (`System Description`): BS-UE partition
  (`associatedUEs`, `IsBlockSchedule`), frame/block/slot hierarchy (`blockDuration`,
  `frameDuration`), keyhole directional antenna and MSR (`keyholeGain`, `totalRadiationGain`,
  `setIntegral_keyholeGain_Icc`, `msrDB`), Eq. (2) (`linkChannelGain`,
  `interCellInterference`, `ueSINR`, `equivChannelGain`), and Eq. (3)
  (`nakagamiPDFReal_eq_paper_formula`, `nakagami_shape_eq_sq_secondMoment_div_variance_sq`).
* `arXiv:2110.08704v1`, Section II-B (`Payoff Maximization`):
  single-user peak power constraint (`sum_associatedUEs_le_iff_of_isBlockSchedule`),
  Eq. (4) (`bsPayoff`, `isUniqueMaxOn_bsPayoff_zero_of_alpha_eq_zero`,
  `isUniqueMaxOn_bsPayoff_pMax_of_beta_eq_zero`), and Eq. (5)
  (`networkPayoff`, `avgBSPayoff`, `avgNetworkPayoff`).
* `arXiv:2110.08704v1`, Section IV-A (`Experiment Setup`):
  3D BS-to-UE Euclidean distance (`bsPos3D`, `uePos3D`, `dist_bsPos3D_uePos3D`) and thermal noise
  formula (`thermalNoiseDBm`, `rpow_thermalNoiseDBm_sub_thirty_div_ten`).
-/

public section

namespace Papers.arxiv_2110_08704

open MeasureTheory ProbabilityTheory Real Set

/-! ### BS-UE Association, Partition, and Single-UE Block Scheduling -/

section Association

variable {B U : Type*}

/-- The finite set $\mathcal{K}_i$ of user equipments associated with base station `i` under the
exogenous association map `servingBS : U → B`. -/
noncomputable def associatedUEs [Fintype U] (servingBS : U → B) (i : B) : Finset U :=
  by classical exact Finset.univ.filter (fun j ↦ servingBS j = i)

/-- Explicit filter characterization of `associatedUEs` when equality on `B` is decidable. -/
theorem associatedUEs_def [Fintype U] [DecidableEq B] (servingBS : U → B) (i : B) :
    associatedUEs servingBS i = Finset.univ.filter (fun j ↦ servingBS j = i) := by
  ext j
  simp [associatedUEs]

@[simp, grind =]
theorem mem_associatedUEs_iff [Fintype U] (servingBS : U → B) (i : B) (j : U) :
    j ∈ associatedUEs servingBS i ↔ servingBS j = i := by
  simp [associatedUEs]

theorem self_mem_associatedUEs [Fintype U] (servingBS : U → B) (j : U) :
    j ∈ associatedUEs servingBS (servingBS j) := by
  rw [mem_associatedUEs_iff]

@[simp]
theorem coe_associatedUEs [Fintype U] (servingBS : U → B) (i : B) :
    (associatedUEs servingBS i : Set U) = servingBS ⁻¹' {i} := by
  ext j
  simp

/-- Distinct base stations have disjoint associated-UE sets:
$\mathcal{K}_i \cap \mathcal{K}_{i'} = \emptyset$ for $i \ne i'$. -/
theorem disjoint_associatedUEs [Fintype U] (servingBS : U → B) {i i' : B} (h : i ≠ i') :
    Disjoint (associatedUEs servingBS i) (associatedUEs servingBS i') := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  rw [mem_associatedUEs_iff] at hj hj'
  exact h (hj.symm.trans hj')

/-- The family of associated-UE sets is pairwise disjoint across all base stations. -/
theorem pairwiseDisjoint_associatedUEs [Fintype U] (servingBS : U → B) :
    (Set.univ : Set B).PairwiseDisjoint (associatedUEs servingBS) := by
  intro i _ i' _ h
  exact disjoint_associatedUEs servingBS h

/-- Every user equipment belongs to the union of associated-UE sets across all base stations:
$\bigcup_{i \in \mathcal{M}} \mathcal{K}_i = \mathcal{K}$. -/
theorem biUnion_associatedUEs_eq_univ [Fintype B] [Fintype U] [DecidableEq U]
    (servingBS : U → B) :
    Finset.univ.biUnion (associatedUEs servingBS) = Finset.univ := by
  ext j
  simp

/-- Set-level union identity $\bigcup_{i} \mathcal{K}_i = \mathcal{K}$ requiring no decidable
equality on `B` or `U`. -/
theorem iUnion_coe_associatedUEs_eq_univ [Fintype U] (servingBS : U → B) :
    (⋃ i : B, (associatedUEs servingBS i : Set U)) = Set.univ := by
  ext j
  simp

/-- Each user equipment is associated with a unique serving base station. -/
theorem existsUnique_mem_associatedUEs [Fintype U] (servingBS : U → B) (j : U) :
    ∃! i : B, j ∈ associatedUEs servingBS i := by
  refine ⟨servingBS j, self_mem_associatedUEs servingBS j, fun i hi ↦ ?_⟩
  exact ((mem_associatedUEs_iff servingBS i j).mp hi).symm

/-- The sum of associated-UE cardinalities across all base stations equals the total number of UEs:
$\sum_{i \in \mathcal{M}} |\mathcal{K}_i| = |\mathcal{K}|$. -/
theorem sum_card_associatedUEs [Fintype B] [Fintype U] (servingBS : U → B) :
    ∑ i : B, (associatedUEs servingBS i).card = Fintype.card U := by
  classical
  rw [← Finset.card_biUnion (fun i _ i' _ h ↦ disjoint_associatedUEs servingBS h),
    biUnion_associatedUEs_eq_univ, Finset.card_univ]

/-- Summing a two-variable quantity over base stations and their associated UEs equals summing
directly over all UEs paired with their serving base station. -/
theorem sum_associatedUEs_eq_sum_univ {M : Type*} [Fintype B] [Fintype U] [AddCommMonoid M]
    (servingBS : U → B) (f : B → U → M) :
    ∑ i : B, ∑ j ∈ associatedUEs servingBS i, f i j = ∑ j : U, f (servingBS j) j := by
  classical
  have hdisj : ((Finset.univ : Finset B) : Set B).PairwiseDisjoint (associatedUEs servingBS) := by
    intro i _ i' _ h
    exact disjoint_associatedUEs servingBS h
  have hcongr : ∑ i : B, ∑ j ∈ associatedUEs servingBS i, f i j =
      ∑ i : B, ∑ j ∈ associatedUEs servingBS i, f (servingBS j) j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(mem_associatedUEs_iff servingBS i j).mp hj]
  rw [hcongr, ← Finset.sum_biUnion hdisj, biUnion_associatedUEs_eq_univ]

theorem associatedUEs_nonempty_iff [Fintype U] (servingBS : U → B) (i : B) :
    (associatedUEs servingBS i).Nonempty ↔ ∃ j : U, servingBS j = i := by
  simp [Finset.Nonempty]

/-- Every base station has a nonempty set of associated UEs ($\mathcal{K}_i \ne \emptyset$ for all
$i$) if and only if the association map `servingBS` is surjective. -/
theorem forall_associatedUEs_nonempty_iff [Fintype U] (servingBS : U → B) :
    (∀ i : B, (associatedUEs servingBS i).Nonempty) ↔ Function.Surjective servingBS := by
  simp [associatedUEs_nonempty_iff, Function.Surjective]

/-- When every base station serves at least one associated UE, the number of base stations does not
exceed the total number of UEs. -/
theorem card_bs_le_card_ue_of_surjective [Fintype B] [Fintype U] {servingBS : U → B}
    (hsurj : Function.Surjective servingBS) :
    Fintype.card B ≤ Fintype.card U := by
  exact Fintype.card_le_of_surjective servingBS hsurj

/-- When every base station in a nonempty network is associated with the same number `c` of UEs,
the total UE count satisfies $K = M c$ and each base station serves $c = K / M$ UEs. -/
theorem card_associatedUEs_eq_div_of_const [Fintype B] [Fintype U] [Nonempty B]
    {servingBS : U → B} {c : ℕ} (hc : ∀ i : B, (associatedUEs servingBS i).card = c) :
    Fintype.card U = Fintype.card B * c ∧ c = Fintype.card U / Fintype.card B := by
  have hsum : Fintype.card U = Fintype.card B * c := by
    rw [← sum_card_associatedUEs servingBS]
    simp [hc]
  refine ⟨hsum, ?_⟩
  rw [hsum, Nat.mul_div_right c Fintype.card_pos]

/-- Predicate asserting that `sched : B → U` selects for each base station `i` a single user
equipment `sched i` belonging to its associated-UE set $\mathcal{K}_i$. -/
def IsBlockSchedule [Fintype U] (servingBS : U → B) (sched : B → U) : Prop :=
  ∀ i : B, sched i ∈ associatedUEs servingBS i

/-- Unfolding characterization of `IsBlockSchedule`. -/
theorem isBlockSchedule_def [Fintype U] (servingBS : U → B) (sched : B → U) :
    IsBlockSchedule servingBS sched ↔ ∀ i : B, sched i ∈ associatedUEs servingBS i := by
  rfl

@[simp, grind =]
theorem isBlockSchedule_iff [Fintype U] (servingBS : U → B) (sched : B → U) :
    IsBlockSchedule servingBS sched ↔ ∀ i : B, servingBS (sched i) = i := by
  simp [IsBlockSchedule]

theorem IsBlockSchedule.mem_associatedUEs [Fintype U] {servingBS : U → B} {sched : B → U}
    (h : IsBlockSchedule servingBS sched) (i : B) :
    sched i ∈ associatedUEs servingBS i := by
  exact h i

theorem IsBlockSchedule.servingBS_eq [Fintype U] {servingBS : U → B} {sched : B → U}
    (h : IsBlockSchedule servingBS sched) (i : B) :
    servingBS (sched i) = i := by
  exact (isBlockSchedule_iff servingBS sched).mp h i

/-- Under a valid block schedule, distinct base stations schedule distinct UEs because their
associated-UE fibers are disjoint. -/
theorem IsBlockSchedule.injective [Fintype U] {servingBS : U → B} {sched : B → U}
    (h : IsBlockSchedule servingBS sched) :
    Function.Injective sched := by
  exact Function.RightInverse.injective h.servingBS_eq

/-- A valid single-UE block schedule exists if and only if every base station has at least one
associated UE (`Function.Surjective servingBS`). -/
theorem exists_isBlockSchedule_iff_surjective [Fintype U] (servingBS : U → B) :
    (∃ sched : B → U, IsBlockSchedule servingBS sched) ↔ Function.Surjective servingBS := by
  simp only [isBlockSchedule_iff, Function.Surjective]
  exact ⟨fun ⟨sched, h⟩ i ↦ ⟨sched i, h i⟩,
    fun h ↦ ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec⟩⟩

/-- When base station `i` allocates zero transmit power to all unscheduled UEs in $\mathcal{K}_i$,
its total transmit power across $\mathcal{K}_i$ equals the power allocated to `sched i`. -/
theorem sum_associatedUEs_eq_single_of_isBlockSchedule [Fintype U] {servingBS : U → B}
    {sched : B → U} (hsched : IsBlockSchedule servingBS sched) {pUE : U → B → ℝ} {i : B}
    (hzero : ∀ j ∈ associatedUEs servingBS i, j ≠ sched i → pUE j i = 0) :
    ∑ j ∈ associatedUEs servingBS i, pUE j i = pUE (sched i) i := by
  exact Finset.sum_eq_single_of_mem (sched i) (hsched i) hzero

/-- Under single-UE scheduling where unscheduled associated UEs receive zero power, the per-BS
instantaneous peak power constraint $\sum_{j \in \mathcal{K}_i} p_{j,i} \le p_i^{\max}$ reduces to
$p_{j_i, i} \le p_i^{\max}$. -/
theorem sum_associatedUEs_le_iff_of_isBlockSchedule [Fintype U] {servingBS : U → B}
    {sched : B → U} (hsched : IsBlockSchedule servingBS sched) {pUE : U → B → ℝ} {pMax : B → ℝ}
    {i : B} (hzero : ∀ j ∈ associatedUEs servingBS i, j ≠ sched i → pUE j i = 0) :
    (∑ j ∈ associatedUEs servingBS i, pUE j i ≤ pMax i) ↔ pUE (sched i) i ≤ pMax i := by
  rw [sum_associatedUEs_eq_single_of_isBlockSchedule hsched hzero]

end Association

/-! ### Time-Frame, Block, and Slot Hierarchy -/

section TimeHierarchy

/-- Duration $T_b = N_b T_s$ (in seconds) of a scheduling block containing `N_b` time slots each of
duration `T_s` seconds. -/
def blockDuration (N_b : ℕ) (T_s : ℝ) : ℝ :=
  (N_b : ℝ) * T_s

/-- Unfolding equation for `blockDuration`. -/
theorem blockDuration_def (N_b : ℕ) (T_s : ℝ) :
    blockDuration N_b T_s = (N_b : ℝ) * T_s := by
  rfl

@[simp, grind =]
theorem blockDuration_zero_slots (T_s : ℝ) : blockDuration 0 T_s = 0 := by
  simp [blockDuration]

@[simp, grind =]
theorem blockDuration_zero_slotDuration (N_b : ℕ) : blockDuration N_b 0 = 0 := by
  simp [blockDuration]

@[simp, grind =]
theorem blockDuration_one_slot (T_s : ℝ) : blockDuration 1 T_s = T_s := by
  simp [blockDuration]

/-- Block duration is nonnegative whenever the slot duration is nonnegative. -/
theorem blockDuration_nonneg {N_b : ℕ} {T_s : ℝ} (hT : 0 ≤ T_s) :
    0 ≤ blockDuration N_b T_s := by
  exact mul_nonneg (Nat.cast_nonneg N_b) hT

/-- Block duration is strictly positive whenever both the slot count and slot duration are
strictly positive. -/
theorem blockDuration_pos {N_b : ℕ} {T_s : ℝ} (hN : 0 < N_b) (hT : 0 < T_s) :
    0 < blockDuration N_b T_s := by
  exact mul_pos (Nat.cast_pos.mpr hN) hT

/-- Duration $T_f = N_f N_b T_s$ (in seconds) of a frame containing `N_f` blocks of `N_b` slots
each of duration `T_s` seconds. -/
def frameDuration (N_f N_b : ℕ) (T_s : ℝ) : ℝ :=
  (N_f : ℝ) * (N_b : ℝ) * T_s

/-- Unfolding equation for `frameDuration`. -/
theorem frameDuration_def (N_f N_b : ℕ) (T_s : ℝ) :
    frameDuration N_f N_b T_s = (N_f : ℝ) * (N_b : ℝ) * T_s := by
  rfl

/-- Frame duration decomposes as the number of blocks per frame times `blockDuration`:
$T_f = N_f T_b$. -/
theorem frameDuration_eq_mul_blockDuration (N_f N_b : ℕ) (T_s : ℝ) :
    frameDuration N_f N_b T_s = (N_f : ℝ) * blockDuration N_b T_s := by
  exact mul_assoc (N_f : ℝ) (N_b : ℝ) T_s

@[simp, grind =]
theorem frameDuration_zero_blocks (N_b : ℕ) (T_s : ℝ) : frameDuration 0 N_b T_s = 0 := by
  simp [frameDuration]

@[simp, grind =]
theorem frameDuration_zero_slots (N_f : ℕ) (T_s : ℝ) : frameDuration N_f 0 T_s = 0 := by
  simp [frameDuration]

@[simp, grind =]
theorem frameDuration_zero_slotDuration (N_f N_b : ℕ) : frameDuration N_f N_b 0 = 0 := by
  simp [frameDuration]

/-- Frame duration is nonnegative whenever the slot duration is nonnegative. -/
theorem frameDuration_nonneg {N_f N_b : ℕ} {T_s : ℝ} (hT : 0 ≤ T_s) :
    0 ≤ frameDuration N_f N_b T_s := by
  rw [frameDuration_eq_mul_blockDuration]
  exact mul_nonneg (Nat.cast_nonneg N_f) (blockDuration_nonneg hT)

/-- Frame duration is strictly positive whenever the block count, slot count, and slot duration
are all strictly positive. -/
theorem frameDuration_pos {N_f N_b : ℕ} {T_s : ℝ} (hNf : 0 < N_f) (hNb : 0 < N_b)
    (hT : 0 < T_s) :
    0 < frameDuration N_f N_b T_s := by
  rw [frameDuration_eq_mul_blockDuration]
  exact mul_pos (Nat.cast_pos.mpr hNf) (blockDuration_pos hNb hT)

end TimeHierarchy

/-! ### Keyhole Directional Antenna Model and Main-to-Side-Lobe Ratio -/

section AntennaModel

/-- Piecewise-constant keyhole directional antenna radiation gain $G(\theta)$, equal to main-lobe
gain `gMax` when $|\theta| \le \Theta / 2$ and side-lobe gain `gMin` when $|\theta| > \Theta / 2$,
where `beamwidth` denotes $\Theta$ (in degrees). -/
noncomputable def keyholeGain (gMax gMin beamwidth θ : ℝ) : ℝ :=
  if |θ| ≤ beamwidth / 2 then gMax else gMin

/-- Unfolding equation for `keyholeGain`. -/
theorem keyholeGain_def (gMax gMin beamwidth θ : ℝ) :
    keyholeGain gMax gMin beamwidth θ = if |θ| ≤ beamwidth / 2 then gMax else gMin := by
  rfl

@[simp, grind =]
theorem keyholeGain_of_abs_le {gMax gMin beamwidth θ : ℝ} (h : |θ| ≤ beamwidth / 2) :
    keyholeGain gMax gMin beamwidth θ = gMax := by
  simp [keyholeGain, h]

@[simp, grind =]
theorem keyholeGain_of_lt_abs {gMax gMin beamwidth θ : ℝ} (h : beamwidth / 2 < |θ|) :
    keyholeGain gMax gMin beamwidth θ = gMin := by
  rw [keyholeGain_def, ite_eq_right_iff]
  intro hle
  exact absurd h (not_lt_of_ge hle)

@[simp, grind =]
theorem keyholeGain_neg (gMax gMin beamwidth θ : ℝ) :
    keyholeGain gMax gMin beamwidth (-θ) = keyholeGain gMax gMin beamwidth θ := by
  simp [keyholeGain]

theorem keyholeGain_zero {gMax gMin beamwidth : ℝ} (hb : 0 ≤ beamwidth) :
    keyholeGain gMax gMin beamwidth 0 = gMax := by
  apply keyholeGain_of_abs_le
  simpa using div_nonneg hb zero_le_two

@[simp, grind =]
theorem keyholeGain_same (g beamwidth θ : ℝ) :
    keyholeGain g g beamwidth θ = g := by
  simp [keyholeGain]

/-- When the side-lobe gain does not exceed the main-lobe gain, `keyholeGain` lies in
`[gMin, gMax]` for every angle `θ`. -/
theorem keyholeGain_mem_Icc {gMax gMin beamwidth θ : ℝ} (h : gMin ≤ gMax) :
    keyholeGain gMax gMin beamwidth θ ∈ Set.Icc gMin gMax := by
  rw [keyholeGain_def]
  split_ifs
  · exact ⟨h, le_rfl⟩
  · exact ⟨le_rfl, h⟩

theorem keyholeGain_nonneg {gMax gMin beamwidth θ : ℝ} (hMax : 0 ≤ gMax) (hMin : 0 ≤ gMin) :
    0 ≤ keyholeGain gMax gMin beamwidth θ := by
  rw [keyholeGain_def]
  split_ifs <;> assumption

theorem keyholeGain_pos {gMax gMin beamwidth θ : ℝ} (hMax : 0 < gMax) (hMin : 0 < gMin) :
    0 < keyholeGain gMax gMin beamwidth θ := by
  rw [keyholeGain_def]
  split_ifs <;> assumption

/-- Total angular radiation gain $E = \Theta G^{\max} + (360 - \Theta) G^{\min}$ over a full
$360^\circ$ azimuth sweep. -/
def totalRadiationGain (gMax gMin beamwidth : ℝ) : ℝ :=
  beamwidth * gMax + (360 - beamwidth) * gMin

/-- Unfolding equation for `totalRadiationGain`. -/
theorem totalRadiationGain_def (gMax gMin beamwidth : ℝ) :
    totalRadiationGain gMax gMin beamwidth = beamwidth * gMax + (360 - beamwidth) * gMin := by
  rfl

@[simp, grind =]
theorem totalRadiationGain_same (g beamwidth : ℝ) :
    totalRadiationGain g g beamwidth = 360 * g := by
  rw [totalRadiationGain_def]
  ring

theorem totalRadiationGain_pos {gMax gMin beamwidth : ℝ} (hMax : 0 < gMax) (hMin : 0 < gMin)
    (hb₀ : 0 ≤ beamwidth) (hb₁ : beamwidth ≤ 360) :
    0 < totalRadiationGain gMax gMin beamwidth := by
  rw [totalRadiationGain_def]
  rcases hb₀.eq_or_lt with rfl | hbpos
  · linarith
  · have h1 : 0 < beamwidth * gMax := mul_pos hbpos hMax
    have h2 : 0 ≤ (360 - beamwidth) * gMin := mul_nonneg (sub_nonneg.mpr hb₁) hMin.le
    linarith

/-- Integrating `keyholeGain` with respect to Lebesgue measure over the full azimuth interval
$[-180, 180]$ yields `totalRadiationGain`:
$\int_{-180}^{180} G(\theta)\, \mathrm{d}\theta = \Theta G^{\max} + (360 - \Theta) G^{\min}$. -/
theorem setIntegral_keyholeGain_Icc (gMax gMin : ℝ) {beamwidth : ℝ}
    (hb₀ : 0 ≤ beamwidth) (hb₁ : beamwidth ≤ 360) :
    ∫ θ in Set.Icc (-180 : ℝ) 180, keyholeGain gMax gMin beamwidth θ =
      totalRadiationGain gMax gMin beamwidth := by
  let S : Set ℝ := Set.Icc (-180 : ℝ) 180
  let M : Set ℝ := Set.Icc (-(beamwidth / 2)) (beamwidth / 2)
  have hMS : M ⊆ S := Set.Icc_subset_Icc (by linarith) (by linarith)
  have hfun : (fun θ : ℝ ↦ keyholeGain gMax gMin beamwidth θ) =
      fun θ ↦ gMin + M.indicator (fun _ ↦ gMax - gMin) θ := by
    ext θ
    rw [keyholeGain_def]
    have hmem : θ ∈ M ↔ |θ| ≤ beamwidth / 2 := by
      simp [M, abs_le]
    by_cases hθ : |θ| ≤ beamwidth / 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hθ h),
        Set.indicator_of_mem (hmem.mpr hθ)]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hθ),
        Set.indicator_of_notMem (mt hmem.mp hθ), add_zero]
  have hS_fin : volume S < ⊤ := by
    simp [S]
  have hint_const : IntegrableOn (fun _ : ℝ ↦ gMin) S volume :=
    integrableOn_const hS_fin.ne
  have hint_ind : IntegrableOn (M.indicator (fun _ : ℝ ↦ gMax - gMin)) S volume :=
    (integrableOn_const hS_fin.ne).indicator measurableSet_Icc
  rw [hfun, integral_add hint_const hint_ind, setIntegral_const,
    setIntegral_indicator measurableSet_Icc, Set.inter_eq_self_of_subset_right hMS,
    setIntegral_const]
  simp only [S, M, Real.volume_real_Icc_of_le (by norm_num : (-180 : ℝ) ≤ 180),
    Real.volume_real_Icc_of_le (by linarith : -(beamwidth / 2) ≤ beamwidth / 2),
    smul_eq_mul, totalRadiationGain_def]
  ring

/-- Main-to-side-lobe radiation gain ratio in decibels:
$\mathrm{MSR} = 10 \log_{10}(G^{\max} / G^{\min})$. -/
noncomputable def msrDB (gMax gMin : ℝ) : ℝ :=
  10 * Real.logb 10 (gMax / gMin)

/-- Unfolding equation for `msrDB`. -/
theorem msrDB_def (gMax gMin : ℝ) :
    msrDB gMax gMin = 10 * Real.logb 10 (gMax / gMin) := by
  rfl

@[simp, grind =]
theorem msrDB_self {g : ℝ} (hg : 0 < g) : msrDB g g = 0 := by
  rw [msrDB_def, div_self hg.ne', Real.logb_one, mul_zero]

/-- For positive antenna gains, the main-to-side-lobe ratio in decibels is zero if and only if the
main-lobe and side-lobe gains coincide. -/
theorem msrDB_eq_zero_iff {gMax gMin : ℝ} (hMax : 0 < gMax) (hMin : 0 < gMin) :
    msrDB gMax gMin = 0 ↔ gMax = gMin := by
  rw [msrDB_def, mul_eq_zero, or_iff_right (by norm_num : (10 : ℝ) ≠ 0),
    Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) (div_pos hMax hMin),
    Real.rpow_zero, eq_comm, div_eq_one_iff_eq hMin.ne']

/-- For positive antenna gains, the main-to-side-lobe ratio in decibels is nonnegative if and only
if $G^{\min} \le G^{\max}$. -/
theorem msrDB_nonneg_iff {gMax gMin : ℝ} (hMax : 0 < gMax) (hMin : 0 < gMin) :
    0 ≤ msrDB gMax gMin ↔ gMin ≤ gMax := by
  rw [msrDB_def, mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < 10),
    ← Real.logb_one (b := 10),
    Real.logb_le_logb (by norm_num) zero_lt_one (div_pos hMax hMin),
    one_le_div hMin]

/-- Side-lobe radiation gain $G^{\min}$ uniquely determined by total radiation energy `E`,
beamwidth $\Theta$, and main-to-side-lobe ratio `msr` (in dB):
$G^{\min} = E / (\Theta \cdot 10^{\mathrm{MSR}/10} + (360 - \Theta))$. -/
noncomputable def sideLobeGainFromMSR (E beamwidth msr : ℝ) : ℝ :=
  E / (beamwidth * (10 : ℝ) ^ (msr / 10) + (360 - beamwidth))

/-- Unfolding equation for `sideLobeGainFromMSR`. -/
theorem sideLobeGainFromMSR_def (E beamwidth msr : ℝ) :
    sideLobeGainFromMSR E beamwidth msr =
      E / (beamwidth * (10 : ℝ) ^ (msr / 10) + (360 - beamwidth)) := by
  rfl

/-- Main-lobe radiation gain $G^{\max} = 10^{\mathrm{MSR}/10} G^{\min}$ determined by total
radiation energy `E`, beamwidth $\Theta$, and main-to-side-lobe ratio `msr` (in dB). -/
noncomputable def mainLobeGainFromMSR (E beamwidth msr : ℝ) : ℝ :=
  (10 : ℝ) ^ (msr / 10) * sideLobeGainFromMSR E beamwidth msr

/-- Unfolding equation for `mainLobeGainFromMSR`. -/
theorem mainLobeGainFromMSR_def (E beamwidth msr : ℝ) :
    mainLobeGainFromMSR E beamwidth msr =
      (10 : ℝ) ^ (msr / 10) * sideLobeGainFromMSR E beamwidth msr := by
  rfl

private lemma msrDenom_pos {beamwidth : ℝ} (hb₀ : 0 ≤ beamwidth) (hb₁ : beamwidth ≤ 360)
    (msr : ℝ) :
    0 < beamwidth * (10 : ℝ) ^ (msr / 10) + (360 - beamwidth) := by
  rcases hb₀.eq_or_lt with rfl | hbpos
  · norm_num
  · have hr : 0 < (10 : ℝ) ^ (msr / 10) := Real.rpow_pos_of_pos (by norm_num) _
    have h1 : 0 < beamwidth * (10 : ℝ) ^ (msr / 10) := mul_pos hbpos hr
    have h2 : 0 ≤ 360 - beamwidth := sub_nonneg.mpr hb₁
    linarith

/-- The recovered side-lobe gain is strictly positive for any positive radiation budget `E` and
beamwidth $\Theta \in [0, 360]$. -/
theorem sideLobeGainFromMSR_pos {E beamwidth : ℝ} (hE : 0 < E) (hb₀ : 0 ≤ beamwidth)
    (hb₁ : beamwidth ≤ 360) (msr : ℝ) :
    0 < sideLobeGainFromMSR E beamwidth msr := by
  exact div_pos hE (msrDenom_pos hb₀ hb₁ msr)

/-- The recovered main-lobe gain is strictly positive for any positive radiation budget `E` and
beamwidth $\Theta \in [0, 360]$. -/
theorem mainLobeGainFromMSR_pos {E beamwidth : ℝ} (hE : 0 < E) (hb₀ : 0 ≤ beamwidth)
    (hb₁ : beamwidth ≤ 360) (msr : ℝ) :
    0 < mainLobeGainFromMSR E beamwidth msr := by
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (sideLobeGainFromMSR_pos hE hb₀ hb₁ msr)

/-- For nonnegative MSR and positive radiation budget, the recovered side-lobe gain does not exceed
the recovered main-lobe gain. -/
theorem sideLobeGainFromMSR_le_mainLobeGainFromMSR {E beamwidth msr : ℝ} (hE : 0 < E)
    (hb₀ : 0 ≤ beamwidth) (hb₁ : beamwidth ≤ 360) (hmsr : 0 ≤ msr) :
    sideLobeGainFromMSR E beamwidth msr ≤ mainLobeGainFromMSR E beamwidth msr := by
  rw [mainLobeGainFromMSR_def]
  have hg : 0 < sideLobeGainFromMSR E beamwidth msr := sideLobeGainFromMSR_pos hE hb₀ hb₁ msr
  have hr : 1 ≤ (10 : ℝ) ^ (msr / 10) :=
    Real.one_le_rpow (by norm_num) (div_nonneg hmsr (by norm_num))
  exact le_mul_of_one_le_left hg.le hr

/-- Round-trip radiation conservation: `mainLobeGainFromMSR` and `sideLobeGainFromMSR` satisfy
$\Theta G^{\max} + (360 - \Theta) G^{\min} = E$. -/
theorem totalRadiationGain_fromMSR (E : ℝ) {beamwidth : ℝ} (hb₀ : 0 ≤ beamwidth)
    (hb₁ : beamwidth ≤ 360) (msr : ℝ) :
    totalRadiationGain (mainLobeGainFromMSR E beamwidth msr)
      (sideLobeGainFromMSR E beamwidth msr) beamwidth = E := by
  rw [totalRadiationGain_def, mainLobeGainFromMSR_def, sideLobeGainFromMSR_def]
  have hD : beamwidth * (10 : ℝ) ^ (msr / 10) + (360 - beamwidth) ≠ 0 :=
    (msrDenom_pos hb₀ hb₁ msr).ne'
  field_simp

/-- Round-trip decibel ratio identity: `msrDB` applied to `mainLobeGainFromMSR` and
`sideLobeGainFromMSR` recovers `msr`. -/
theorem msrDB_fromMSR {E beamwidth : ℝ} (hE : 0 < E) (hb₀ : 0 ≤ beamwidth)
    (hb₁ : beamwidth ≤ 360) (msr : ℝ) :
    msrDB (mainLobeGainFromMSR E beamwidth msr) (sideLobeGainFromMSR E beamwidth msr) = msr := by
  have hg : sideLobeGainFromMSR E beamwidth msr ≠ 0 :=
    (sideLobeGainFromMSR_pos hE hb₀ hb₁ msr).ne'
  rw [msrDB_def, mainLobeGainFromMSR_def, mul_div_cancel_right₀ _ hg,
    Real.logb_rpow (by norm_num) (by norm_num)]
  ring

/-- Omnidirectional specialization ($\mathrm{MSR} = 0$ dB): side-lobe gain equals $E / 360$. -/
@[simp, grind =]
theorem sideLobeGainFromMSR_zero (E beamwidth : ℝ) :
    sideLobeGainFromMSR E beamwidth 0 = E / 360 := by
  rw [sideLobeGainFromMSR_def]
  norm_num

/-- Omnidirectional specialization ($\mathrm{MSR} = 0$ dB): main-lobe gain equals $E / 360$. -/
@[simp, grind =]
theorem mainLobeGainFromMSR_zero (E beamwidth : ℝ) :
    mainLobeGainFromMSR E beamwidth 0 = E / 360 := by
  rw [mainLobeGainFromMSR_def, sideLobeGainFromMSR_zero]
  norm_num

/-- Omnidirectional specialization ($\mathrm{MSR} = 0$ dB): directional keyhole gain is uniformly
$E / 360$ in every direction $\theta$. -/
theorem keyholeGain_fromMSR_zero (E beamwidth θ : ℝ) :
    keyholeGain (mainLobeGainFromMSR E beamwidth 0)
      (sideLobeGainFromMSR E beamwidth 0) beamwidth θ = E / 360 := by
  simp

/-- Increasing MSR strictly decreases side-lobe energy leakage $G^{\min}$ for any fixed radiation
budget $E > 0$ and beamwidth $\Theta \in (0, 360]$. -/
theorem strictAnti_sideLobeGainFromMSR {E beamwidth : ℝ} (hE : 0 < E) (hb₀ : 0 < beamwidth)
    (hb₁ : beamwidth ≤ 360) :
    StrictAnti (sideLobeGainFromMSR E beamwidth) := by
  intro m₁ m₂ hm
  rw [sideLobeGainFromMSR_def, sideLobeGainFromMSR_def]
  have hr : (10 : ℝ) ^ (m₁ / 10) < (10 : ℝ) ^ (m₂ / 10) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (div_lt_div_of_pos_right hm (by norm_num))
  have hD₁ : 0 < beamwidth * (10 : ℝ) ^ (m₁ / 10) + (360 - beamwidth) :=
    msrDenom_pos hb₀.le hb₁ m₁
  have hDlt : beamwidth * (10 : ℝ) ^ (m₁ / 10) + (360 - beamwidth) <
      beamwidth * (10 : ℝ) ^ (m₂ / 10) + (360 - beamwidth) :=
    add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hr hb₀) le_rfl
  exact div_lt_div_of_pos_left hE hD₁ hDlt

/-- Increasing MSR strictly concentrates radiation into the main lobe $G^{\max}$ for any fixed
radiation budget $E > 0$ and beamwidth $\Theta \in [0, 360)$. -/
theorem strictMono_mainLobeGainFromMSR {E beamwidth : ℝ} (hE : 0 < E) (hb₀ : 0 ≤ beamwidth)
    (hb₁ : beamwidth < 360) :
    StrictMono (mainLobeGainFromMSR E beamwidth) := by
  intro m₁ m₂ hm
  rw [mainLobeGainFromMSR_def, mainLobeGainFromMSR_def,
    sideLobeGainFromMSR_def, sideLobeGainFromMSR_def,
     ← mul_div_assoc, ← mul_div_assoc]
  have hD₁ : 0 < beamwidth * (10 : ℝ) ^ (m₁ / 10) + (360 - beamwidth) :=
    msrDenom_pos hb₀ hb₁.le m₁
  have hD₂ : 0 < beamwidth * (10 : ℝ) ^ (m₂ / 10) + (360 - beamwidth) :=
    msrDenom_pos hb₀ hb₁.le m₂
  rw [div_lt_div_iff₀ hD₁ hD₂]
  have hr : (10 : ℝ) ^ (m₁ / 10) < (10 : ℝ) ^ (m₂ / 10) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (div_lt_div_of_pos_right hm (by norm_num))
  have hdiff : 0 < E * (360 - beamwidth) * ((10 : ℝ) ^ (m₂ / 10) - (10 : ℝ) ^ (m₁ / 10)) :=
    mul_pos (mul_pos hE (sub_pos.mpr hb₁)) (sub_pos.mpr hr)
  linarith

end AntennaModel

/-! ### Channel Gains, Inter-Cell Interference, SINR, and Equivalent Channel Gain -/

section ChannelAndSINR

/-- Composite downlink channel power gain $G_{j,i}^{\mathrm{UE}} G_{j,i}^{\mathrm{BS}}
|h_{j,i}|^2 d_{j,i}^{-\eta}$ between user equipment `j` and base station `i`. -/
noncomputable def linkChannelGain (gUE gBS fadingAmp dist pathLossExp : ℝ) : ℝ :=
  gUE * gBS * |fadingAmp| ^ 2 * dist ^ (-pathLossExp)

/-- Unfolding equation for `linkChannelGain`. -/
theorem linkChannelGain_def (gUE gBS fadingAmp dist pathLossExp : ℝ) :
    linkChannelGain gUE gBS fadingAmp dist pathLossExp =
      gUE * gBS * |fadingAmp| ^ 2 * dist ^ (-pathLossExp) := by
  rfl

/-- Since `fadingAmp` is real, $|h|^2$ coincides with $h^2$ in `linkChannelGain`. -/
theorem linkChannelGain_eq_sq (gUE gBS fadingAmp dist pathLossExp : ℝ) :
    linkChannelGain gUE gBS fadingAmp dist pathLossExp =
      gUE * gBS * fadingAmp ^ 2 * dist ^ (-pathLossExp) := by
  rw [linkChannelGain_def, sq_abs]

/-- Composite channel power gain is nonnegative whenever directional gains and distance are
nonnegative. -/
theorem linkChannelGain_nonneg {gUE gBS : ℝ} (hUE : 0 ≤ gUE) (hBS : 0 ≤ gBS)
    (fadingAmp : ℝ) {dist : ℝ} (hd : 0 ≤ dist) (pathLossExp : ℝ) :
    0 ≤ linkChannelGain gUE gBS fadingAmp dist pathLossExp := by
  rw [linkChannelGain_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg hUE hBS) (sq_nonneg |fadingAmp|))
    (Real.rpow_nonneg hd (-pathLossExp))

/-- Composite channel power gain is strictly positive whenever directional gains and distance are
strictly positive and the fading amplitude is nonzero. -/
theorem linkChannelGain_pos {gUE gBS fadingAmp dist : ℝ} (hUE : 0 < gUE) (hBS : 0 < gBS)
    (hf : fadingAmp ≠ 0) (hd : 0 < dist) (pathLossExp : ℝ) :
    0 < linkChannelGain gUE gBS fadingAmp dist pathLossExp := by
  rw [linkChannelGain_def]
  exact mul_pos (mul_pos (mul_pos hUE hBS) (sq_pos_of_pos (abs_pos.mpr hf)))
    (Real.rpow_pos_of_pos hd (-pathLossExp))

variable {B U : Type*} [Fintype B]

/-- Aggregate inter-cell interference power $I_{j,i} = \sum_{\ell \in \mathcal{M} \setminus \{i\}}
p_\ell G_{j,\ell}$ received at user equipment `j` when served by base station `i`. -/
noncomputable def interCellInterference (p : B → ℝ) (linkGain : U → B → ℝ) (j : U) (i : B) : ℝ :=
  by classical exact ∑ ℓ ∈ Finset.univ.erase i, p ℓ * linkGain j ℓ

/-- Explicit `Finset.erase` formula for `interCellInterference` under decidable equality on `B`. -/
theorem interCellInterference_def [DecidableEq B] (p : B → ℝ) (linkGain : U → B → ℝ)
    (j : U) (i : B) :
    interCellInterference p linkGain j i = ∑ ℓ ∈ Finset.univ.erase i, p ℓ * linkGain j ℓ := by
  classical
  rw [interCellInterference]
  congr 1
  ext ℓ
  simp

/-- Decidable-equality-free representation of `interCellInterference` as total received BS power
minus the serving link's own signal power. -/
theorem interCellInterference_eq_sum_sub (p : B → ℝ) (linkGain : U → B → ℝ) (j : U) (i : B) :
    interCellInterference p linkGain j i = (∑ ℓ : B, p ℓ * linkGain j ℓ) - p i * linkGain j i := by
  classical
  rw [interCellInterference_def,
    ← Finset.sum_erase_add Finset.univ (fun ℓ ↦ p ℓ * linkGain j ℓ) (Finset.mem_univ i),
    add_sub_cancel_right]

/-- Aggregate inter-cell interference is nonnegative under nonnegative transmit powers and channel
gains. -/
theorem interCellInterference_nonneg {p : B → ℝ} {linkGain : U → B → ℝ}
    (hp : ∀ ℓ, 0 ≤ p ℓ) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ) (j : U) (i : B) :
    0 ≤ interCellInterference p linkGain j i := by
  classical
  rw [interCellInterference_def]
  exact Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hp ℓ) (hg j ℓ)

/-- `interCellInterference p linkGain j i` depends only on the transmit powers $p_\ell$ of other
base stations $\ell \ne i$. -/
theorem interCellInterference_congr_other {p q : B → ℝ} (linkGain : U → B → ℝ) (j : U) {i : B}
    (h : ∀ ℓ, ℓ ≠ i → p ℓ = q ℓ) :
    interCellInterference p linkGain j i = interCellInterference q linkGain j i := by
  classical
  rw [interCellInterference_def, interCellInterference_def]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [h ℓ (Finset.ne_of_mem_erase hℓ)]

/-- Monotonicity of inter-cell interference with respect to other base stations' transmit powers
under nonnegative link gains. -/
theorem interCellInterference_mono_other {p q : B → ℝ} {linkGain : U → B → ℝ} {i : B}
    (hpq : ∀ ℓ, ℓ ≠ i → p ℓ ≤ q ℓ) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ) (j : U) :
    interCellInterference p linkGain j i ≤ interCellInterference q linkGain j i := by
  classical
  rw [interCellInterference_def, interCellInterference_def]
  exact Finset.sum_le_sum fun ℓ hℓ ↦
    mul_le_mul_of_nonneg_right (hpq ℓ (Finset.ne_of_mem_erase hℓ)) (hg j ℓ)

@[simp, grind =]
theorem interCellInterference_zero_power (linkGain : U → B → ℝ) (j : U) (i : B) :
    interCellInterference 0 linkGain j i = 0 := by
  classical
  simp [interCellInterference_def]

@[simp, grind =]
theorem interCellInterference_update_self [DecidableEq B] (p : B → ℝ) (linkGain : U → B → ℝ)
    (j : U) (i : B) (x : ℝ) :
    interCellInterference (Function.update p i x) linkGain j i =
      interCellInterference p linkGain j i := by
  exact interCellInterference_congr_other linkGain j fun _ hℓ ↦ Function.update_of_ne hℓ x p

/-- Total interference-plus-noise power $I_{j,i} + \sigma^2$ is strictly positive whenever
transmit powers and channel gains are nonnegative and thermal noise power is positive. -/
theorem interCellInterference_add_noisePow_pos {p : B → ℝ} {linkGain : U → B → ℝ}
    {noisePow : ℝ} (hp : ∀ ℓ, 0 ≤ p ℓ) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ) (hσ : 0 < noisePow)
    (j : U) (i : B) :
    0 < interCellInterference p linkGain j i + noisePow := by
  exact add_pos_of_nonneg_of_pos (interCellInterference_nonneg hp hg j i) hσ

/-- Signal-to-interference-plus-noise ratio $\mathrm{SINR}_{j,i} = p_i G_{j,i} / (I_{j,i} +
\sigma^2)$ at user equipment `j` served by base station `i`. -/
noncomputable def ueSINR (p : B → ℝ) (linkGain : U → B → ℝ) (noisePow : ℝ) (j : U) (i : B) : ℝ :=
  (p i * linkGain j i) / (interCellInterference p linkGain j i + noisePow)

/-- Unfolding equation for `ueSINR`. -/
theorem ueSINR_def (p : B → ℝ) (linkGain : U → B → ℝ) (noisePow : ℝ) (j : U) (i : B) :
    ueSINR p linkGain noisePow j i =
      (p i * linkGain j i) / (interCellInterference p linkGain j i + noisePow) := by
  rfl

/-- Equivalent channel gain $g_{j,i} = G_{j,i} / (I_{j,i} + \sigma^2)$ between user equipment `j`
and base station `i`, normalizing the direct link gain by aggregate inter-cell interference plus
noise. -/
noncomputable def equivChannelGain (p : B → ℝ) (linkGain : U → B → ℝ) (noisePow : ℝ)
    (j : U) (i : B) : ℝ :=
  linkGain j i / (interCellInterference p linkGain j i + noisePow)

/-- Unfolding equation for `equivChannelGain`. -/
theorem equivChannelGain_def (p : B → ℝ) (linkGain : U → B → ℝ) (noisePow : ℝ)
    (j : U) (i : B) :
    equivChannelGain p linkGain noisePow j i =
      linkGain j i / (interCellInterference p linkGain j i + noisePow) := by
  rfl

/-- Downlink SINR factors as own transmit power times the equivalent channel gain:
$\mathrm{SINR}_{j,i} = p_i g_{j,i}$. -/
theorem ueSINR_eq_mul_equivChannelGain (p : B → ℝ) (linkGain : U → B → ℝ) (noisePow : ℝ)
    (j : U) (i : B) :
    ueSINR p linkGain noisePow j i = p i * equivChannelGain p linkGain noisePow j i := by
  exact mul_div_assoc (p i) (linkGain j i) (interCellInterference p linkGain j i + noisePow)

/-- For nonzero transmit power $p_i \ne 0$, dividing $\mathrm{SINR}_{j,i}$ by $p_i$ recovers
`equivChannelGain`. -/
theorem ueSINR_div_eq_equivChannelGain {p : B → ℝ} (linkGain : U → B → ℝ) (noisePow : ℝ)
    (j : U) {i : B} (hp : p i ≠ 0) :
    ueSINR p linkGain noisePow j i / p i = equivChannelGain p linkGain noisePow j i := by
  rw [ueSINR_eq_mul_equivChannelGain, mul_div_cancel_left₀ _ hp]

/-- `equivChannelGain p linkGain noisePow j i` depends only on the transmit powers $p_\ell$ of
interfering base stations $\ell \ne i$. -/
theorem equivChannelGain_congr_other {p q : B → ℝ} (linkGain : U → B → ℝ) (noisePow : ℝ)
    (j : U) {i : B} (h : ∀ ℓ, ℓ ≠ i → p ℓ = q ℓ) :
    equivChannelGain p linkGain noisePow j i = equivChannelGain q linkGain noisePow j i := by
  rw [equivChannelGain_def, equivChannelGain_def, interCellInterference_congr_other linkGain j h]

@[simp, grind =]
theorem equivChannelGain_update_self [DecidableEq B] (p : B → ℝ) (linkGain : U → B → ℝ)
    (noisePow : ℝ) (j : U) (i : B) (x : ℝ) :
    equivChannelGain (Function.update p i x) linkGain noisePow j i =
      equivChannelGain p linkGain noisePow j i := by
  exact equivChannelGain_congr_other linkGain noisePow j fun _ hℓ ↦ Function.update_of_ne hℓ x p

@[simp, grind =]
theorem ueSINR_update_self [DecidableEq B] (p : B → ℝ) (linkGain : U → B → ℝ) (noisePow : ℝ)
    (j : U) (i : B) (x : ℝ) :
    ueSINR (Function.update p i x) linkGain noisePow j i =
      x * equivChannelGain p linkGain noisePow j i := by
  rw [ueSINR_eq_mul_equivChannelGain, Function.update_self, equivChannelGain_update_self]

@[simp, grind =]
theorem ueSINR_zero_power (linkGain : U → B → ℝ) (noisePow : ℝ) (j : U) (i : B) :
    ueSINR 0 linkGain noisePow j i = 0 := by
  simp [ueSINR_def]

/-- Equivalent channel gain is nonnegative under nonnegative powers, nonnegative link gains, and
positive noise power. -/
theorem equivChannelGain_nonneg {p : B → ℝ} {linkGain : U → B → ℝ} {noisePow : ℝ}
    (hp : ∀ ℓ, 0 ≤ p ℓ) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ) (hσ : 0 < noisePow)
    (j : U) (i : B) :
    0 ≤ equivChannelGain p linkGain noisePow j i := by
  exact div_nonneg (hg j i) (interCellInterference_add_noisePow_pos hp hg hσ j i).le

/-- Equivalent channel gain is strictly positive whenever the direct link gain and thermal noise
power are strictly positive and all powers and link gains are nonnegative. -/
theorem equivChannelGain_pos {p : B → ℝ} {linkGain : U → B → ℝ} {noisePow : ℝ} {j : U} {i : B}
    (hp : ∀ ℓ, 0 ≤ p ℓ) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ) (hg_pos : 0 < linkGain j i)
    (hσ : 0 < noisePow) :
    0 < equivChannelGain p linkGain noisePow j i := by
  exact div_pos hg_pos (interCellInterference_add_noisePow_pos hp hg hσ j i)

/-- Downlink SINR is nonnegative under nonnegative transmit powers, nonnegative link gains, and
positive noise power. -/
theorem ueSINR_nonneg {p : B → ℝ} {linkGain : U → B → ℝ} {noisePow : ℝ}
    (hp : ∀ ℓ, 0 ≤ p ℓ) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ) (hσ : 0 < noisePow)
    (j : U) (i : B) :
    0 ≤ ueSINR p linkGain noisePow j i := by
  rw [ueSINR_eq_mul_equivChannelGain]
  exact mul_nonneg (hp i) (equivChannelGain_nonneg hp hg hσ j i)

/-- Strict positivity of $1 + \mathrm{SINR}_{j,i}$, guarding the natural logarithm in Shannon-type
payoff and rate expressions. -/
theorem one_add_ueSINR_pos {p : B → ℝ} {linkGain : U → B → ℝ} {noisePow : ℝ}
    (hp : ∀ ℓ, 0 ≤ p ℓ) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ) (hσ : 0 < noisePow)
    (j : U) (i : B) :
    0 < 1 + ueSINR p linkGain noisePow j i := by
  exact add_pos_of_pos_of_nonneg zero_lt_one (ueSINR_nonneg hp hg hσ j i)

/-- Reciprocal identity $g_{j,i}^{-1} = (I_{j,i} + \sigma^2) / G_{j,i}$, expressing the inverse
equivalent channel gain as an affine function of interfering transmit powers. -/
theorem inv_equivChannelGain_eq (p : B → ℝ) (linkGain : U → B → ℝ) (noisePow : ℝ)
    (j : U) (i : B) :
    (equivChannelGain p linkGain noisePow j i)⁻¹ =
      (interCellInterference p linkGain j i + noisePow) / linkGain j i := by
  rw [equivChannelGain_def, inv_div]

/-- Difference of inverse equivalent channel gains cancels thermal noise and scales the inter-cell
interference difference by $1 / G_{j,i}$. -/
theorem inv_equivChannelGain_sub_inv_equivChannelGain (p q : B → ℝ) (linkGain : U → B → ℝ)
    (noisePow : ℝ) (j : U) (i : B) :
    (equivChannelGain p linkGain noisePow j i)⁻¹ -
        (equivChannelGain q linkGain noisePow j i)⁻¹ =
      (interCellInterference p linkGain j i - interCellInterference q linkGain j i) /
        linkGain j i := by
  rw [inv_equivChannelGain_eq, inv_equivChannelGain_eq, ← sub_div, add_sub_add_right_eq_sub]

end ChannelAndSINR

/-! ### Nakagami-m Small-Scale Fading Law and Moment Identities -/

section NakagamiFading

/-- On the positive half-line $h > 0$ with valid parameters $\mu, \Omega > 0$,
`TauCeti.Probability.nakagamiPDFReal` agrees with
$f(h; \mu, \Omega) = \frac{2 \mu^\mu}{\Gamma(\mu) \Omega^\mu} h^{2\mu - 1}
\exp\!\left(-\frac{\mu}{\Omega} h^2\right)$. -/
theorem nakagamiPDFReal_eq_paper_formula {μ Ω h : ℝ} (hμ : 0 < μ) (hΩ : 0 < Ω) (hh : 0 < h) :
    TauCeti.Probability.nakagamiPDFReal μ Ω h =
      (2 * μ ^ μ / (Real.Gamma μ * Ω ^ μ)) * h ^ (2 * μ - 1) *
        Real.exp (-(μ / Ω) * h ^ 2) := by
  rw [TauCeti.Probability.nakagamiPDFReal_of_pos hμ hΩ hh, Real.div_rpow hμ.le hΩ.le μ]
  have hneg : -(μ / Ω * h ^ 2) = -(μ / Ω) * h ^ 2 := by ring
  rw [hneg]
  ring

/-- The Nakagami-m real probability density integrates to $1$ over $[0, \infty)$. -/
theorem setIntegral_nakagamiPDFReal_Ici_zero {μ Ω : ℝ} (hμ : 0 < μ) (hΩ : 0 < Ω) :
    ∫ h in Set.Ici (0 : ℝ), TauCeti.Probability.nakagamiPDFReal μ Ω h = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun h hh ↦
    TauCeti.Probability.nakagamiPDFReal_of_nonpos (le_of_not_ge hh)]
  exact TauCeti.Probability.integral_nakagamiPDFReal hμ hΩ

/-- The spread parameter $\Omega$ of a Nakagami-m fading variable equals its second moment
$\mathbb{E}[h^2] = \Omega$. -/
theorem secondMoment_nakagamiMeasure_eq {μ Ω : ℝ} (hμ : 0 < μ) (hΩ : 0 < Ω) :
    ∫ h, h ^ 2 ∂TauCeti.Probability.nakagamiMeasure μ Ω = Ω := by
  exact TauCeti.Probability.integral_sq_nakagamiMeasure hμ hΩ

/-- Fourth moment of a Nakagami-m fading variable:
$\mathbb{E}[h^4] = \Omega^2 (\mu + 1) / \mu$. -/
theorem fourthMoment_nakagamiMeasure_eq {μ Ω : ℝ} (hμ : 0 < μ) (hΩ : 0 < Ω) :
    ∫ h, h ^ 4 ∂TauCeti.Probability.nakagamiMeasure μ Ω = Ω ^ 2 * (μ + 1) / μ := by
  rw [TauCeti.Probability.integral_pow_nakagamiMeasure hμ hΩ 4]
  have hexp : ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) := by norm_num
  have harg : μ + ((2 : ℕ) : ℝ) = μ + 1 + 1 := by push_cast; ring
  rw [hexp, Real.rpow_natCast, harg,
    Real.Gamma_add_one (by positivity : μ + 1 ≠ 0), Real.Gamma_add_one hμ.ne']
  have hG : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  have hμ0 : μ ≠ 0 := hμ.ne'
  field_simp

/-- Variance of the squared fading amplitude $h^2$ under `TauCeti.Probability.nakagamiMeasure`:
$\mathrm{Var}(h^2) = \Omega^2 / \mu$. -/
theorem variance_sq_nakagamiMeasure_eq {μ Ω : ℝ} (hμ : 0 < μ) (hΩ : 0 < Ω) :
    ProbabilityTheory.variance (fun h : ℝ ↦ h ^ 2) (TauCeti.Probability.nakagamiMeasure μ Ω) =
      Ω ^ 2 / μ := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hμ hΩ
  have hLp : MemLp (fun h : ℝ ↦ h ^ 2) 2 (TauCeti.Probability.nakagamiMeasure μ Ω) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    simpa only [← pow_mul] using TauCeti.Probability.integrable_pow_nakagamiMeasure μ Ω 4
  rw [ProbabilityTheory.variance_eq_sub hLp]
  simp only [Pi.pow_apply, ← pow_mul, fourthMoment_nakagamiMeasure_eq hμ hΩ,
    secondMoment_nakagamiMeasure_eq hμ hΩ]
  have hμ0 : μ ≠ 0 := hμ.ne'
  field_simp
  ring

/-- Nakagami shape parameter identity $\mathbb{E}[h^2]^2 / \mathrm{Var}(h^2) = \mu$ for all
$\mu > 0$ and $\Omega > 0$. -/
theorem nakagami_shape_eq_sq_secondMoment_div_variance_sq {μ Ω : ℝ} (hμ : 0 < μ) (hΩ : 0 < Ω) :
    (∫ h, h ^ 2 ∂TauCeti.Probability.nakagamiMeasure μ Ω) ^ 2 /
        ProbabilityTheory.variance (fun h : ℝ ↦ h ^ 2)
          (TauCeti.Probability.nakagamiMeasure μ Ω) = μ := by
  rw [secondMoment_nakagamiMeasure_eq hμ hΩ, variance_sq_nakagamiMeasure_eq hμ hΩ]
  have hΩ0 : Ω ≠ 0 := hΩ.ne'
  have hμ0 : μ ≠ 0 := hμ.ne'
  field_simp

end NakagamiFading

/-! ### Instantaneous and Long-Term Average Payoff Functions and Boundary Regimes -/

section Payoff

variable {B U : Type*} [Fintype B]

/-- Instantaneous per-second payoff $R_i(\bm{p}) = \alpha_i W \log(1 + \mathrm{SINR}_{j_i, i}) -
\beta_i p_i$ of base station `i` under power allocation profile `p : B → ℝ` and block schedule
`sched : B → U` (using the natural logarithm `Real.log`). -/
noncomputable def bsPayoff (α β : B → ℝ) (W : ℝ) (sched : B → U) (linkGain : U → B → ℝ)
    (noisePow : ℝ) (i : B) (p : B → ℝ) : ℝ :=
  α i * W * Real.log (1 + ueSINR p linkGain noisePow (sched i) i) - β i * p i

/-- Unfolding equation for `bsPayoff`. -/
theorem bsPayoff_def (α β : B → ℝ) (W : ℝ) (sched : B → U) (linkGain : U → B → ℝ)
    (noisePow : ℝ) (i : B) (p : B → ℝ) :
    bsPayoff α β W sched linkGain noisePow i p =
      α i * W * Real.log (1 + ueSINR p linkGain noisePow (sched i) i) - β i * p i := by
  rfl

/-- Representation of `bsPayoff` in terms of `equivChannelGain`:
$R_i(\bm{p}) = \alpha_i W \log(1 + p_i g_{j_i, i}) - \beta_i p_i$. -/
theorem bsPayoff_eq_using_equivChannelGain (α β : B → ℝ) (W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (i : B) (p : B → ℝ) :
    bsPayoff α β W sched linkGain noisePow i p =
      α i * W * Real.log (1 + p i * equivChannelGain p linkGain noisePow (sched i) i) -
        β i * p i := by
  rw [bsPayoff_def, ueSINR_eq_mul_equivChannelGain]

/-- Scaling `bsPayoff` by a slot duration `T_s` yields the slot-level throughput-minus-energy
reward $\alpha_i (T_s W \log(1 + \mathrm{SINR}_{j_i, i})) - \beta_i (T_s p_i)$. -/
theorem mul_bsPayoff_eq (T_s : ℝ) (α β : B → ℝ) (W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (i : B) (p : B → ℝ) :
    T_s * bsPayoff α β W sched linkGain noisePow i p =
      α i * (T_s * W * Real.log (1 + ueSINR p linkGain noisePow (sched i) i)) -
        β i * (T_s * p i) := by
  rw [bsPayoff_def]
  ring

@[simp, grind =]
theorem bsPayoff_update_self [DecidableEq B] (α β : B → ℝ) (W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (i : B) (p : B → ℝ) (x : ℝ) :
    bsPayoff α β W sched linkGain noisePow i (Function.update p i x) =
      α i * W * Real.log (1 + x * equivChannelGain p linkGain noisePow (sched i) i) -
        β i * x := by
  rw [bsPayoff_def, ueSINR_update_self, Function.update_self]

@[simp, grind =]
theorem bsPayoff_zero_power (α β : B → ℝ) (W : ℝ) (sched : B → U) (linkGain : U → B → ℝ)
    (noisePow : ℝ) (i : B) :
    bsPayoff α β W sched linkGain noisePow i 0 = 0 := by
  simp [bsPayoff_def]

/-- Aggregate network payoff $R(\bm{p}) = \sum_{i \in \mathcal{M}} R_i(\bm{p})$ summed across all
base stations. -/
noncomputable def networkPayoff (α β : B → ℝ) (W : ℝ) (sched : B → U) (linkGain : U → B → ℝ)
    (noisePow : ℝ) (p : B → ℝ) : ℝ :=
  ∑ i : B, bsPayoff α β W sched linkGain noisePow i p

/-- Unfolding equation for `networkPayoff`. -/
theorem networkPayoff_def (α β : B → ℝ) (W : ℝ) (sched : B → U) (linkGain : U → B → ℝ)
    (noisePow : ℝ) (p : B → ℝ) :
    networkPayoff α β W sched linkGain noisePow p =
      ∑ i : B, bsPayoff α β W sched linkGain noisePow i p := by
  rfl

@[simp, grind =]
theorem networkPayoff_zero_power (α β : B → ℝ) (W : ℝ) (sched : B → U) (linkGain : U → B → ℝ)
    (noisePow : ℝ) :
    networkPayoff α β W sched linkGain noisePow 0 = 0 := by
  simp [networkPayoff_def]

/-- Finite-horizon time-averaged payoff $\frac{1}{T} \sum_{t=0}^{T-1} R_i(\bm{p}(t))$ of base
station `i` over `T` slots. -/
noncomputable def avgBSPayoff (α β : B → ℝ) (W : ℝ) (sched : B → U) (linkGain : U → B → ℝ)
    (noisePow : ℝ) (pSeq : ℕ → B → ℝ) (i : B) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, bsPayoff α β W sched linkGain noisePow i (pSeq t)) / (T : ℝ)

/-- Unfolding equation for `avgBSPayoff`. -/
theorem avgBSPayoff_def (α β : B → ℝ) (W : ℝ) (sched : B → U) (linkGain : U → B → ℝ)
    (noisePow : ℝ) (pSeq : ℕ → B → ℝ) (i : B) (T : ℕ) :
    avgBSPayoff α β W sched linkGain noisePow pSeq i T =
      (∑ t ∈ Finset.range T, bsPayoff α β W sched linkGain noisePow i (pSeq t)) / (T : ℝ) := by
  rfl

@[simp, grind =]
theorem avgBSPayoff_zero_horizon (α β : B → ℝ) (W : ℝ) (sched : B → U) (linkGain : U → B → ℝ)
    (noisePow : ℝ) (pSeq : ℕ → B → ℝ) (i : B) :
    avgBSPayoff α β W sched linkGain noisePow pSeq i 0 = 0 := by
  simp [avgBSPayoff_def]

/-- Finite-horizon time-averaged network sum payoff $\frac{1}{T} \sum_{t=0}^{T-1} R(\bm{p}(t))$
over `T` slots. -/
noncomputable def avgNetworkPayoff (α β : B → ℝ) (W : ℝ) (sched : B → U) (linkGain : U → B → ℝ)
    (noisePow : ℝ) (pSeq : ℕ → B → ℝ) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, networkPayoff α β W sched linkGain noisePow (pSeq t)) / (T : ℝ)

/-- Unfolding equation for `avgNetworkPayoff`. -/
theorem avgNetworkPayoff_def (α β : B → ℝ) (W : ℝ) (sched : B → U) (linkGain : U → B → ℝ)
    (noisePow : ℝ) (pSeq : ℕ → B → ℝ) (T : ℕ) :
    avgNetworkPayoff α β W sched linkGain noisePow pSeq T =
      (∑ t ∈ Finset.range T, networkPayoff α β W sched linkGain noisePow (pSeq t)) / (T : ℝ) := by
  rfl

@[simp, grind =]
theorem avgNetworkPayoff_zero_horizon (α β : B → ℝ) (W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (pSeq : ℕ → B → ℝ) :
    avgNetworkPayoff α β W sched linkGain noisePow pSeq 0 = 0 := by
  simp [avgNetworkPayoff_def]

/-- The time-averaged network payoff equals the sum across all base stations of their individual
time-averaged payoffs. -/
theorem avgNetworkPayoff_eq_sum_avgBSPayoff (α β : B → ℝ) (W : ℝ) (sched : B → U)
    (linkGain : U → B → ℝ) (noisePow : ℝ) (pSeq : ℕ → B → ℝ) (T : ℕ) :
    avgNetworkPayoff α β W sched linkGain noisePow pSeq T =
      ∑ i : B, avgBSPayoff α β W sched linkGain noisePow pSeq i T := by
  rw [avgNetworkPayoff_def]
  simp_rw [networkPayoff_def, avgBSPayoff_def, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- Zero-throughput-weight boundary regime ($\alpha_i = 0$, $\beta_i > 0$): zero transmit power
$x = 0$ is the unique maximizer of base station `i`'s payoff over $[0, p^{\max}]$. -/
theorem isUniqueMaxOn_bsPayoff_zero_of_alpha_eq_zero [DecidableEq B]
    {α β : B → ℝ} {W : ℝ} {sched : B → U} {linkGain : U → B → ℝ} {noisePow : ℝ}
    {i : B} {p : B → ℝ} {pMax : ℝ}
    (hα : α i = 0) (hβ : 0 < β i) (hpMax : 0 ≤ pMax) (x : ℝ) :
    (x ∈ Set.Icc 0 pMax ∧
      IsMaxOn (fun y ↦ bsPayoff α β W sched linkGain noisePow i (Function.update p i y))
        (Set.Icc 0 pMax) x) ↔ x = 0 := by
  rw [isMaxOn_iff]
  have heval : ∀ y : ℝ,
      bsPayoff α β W sched linkGain noisePow i (Function.update p i y) = -β i * y := by
    intro y
    rw [bsPayoff_update_self, hα]
    ring
  constructor
  · rintro ⟨hx, hmax⟩
    have hle := hmax 0 ⟨le_rfl, hpMax⟩
    rw [heval 0, heval x] at hle
    nlinarith [hx.1]
  · rintro rfl
    refine ⟨⟨le_rfl, hpMax⟩, fun y hy ↦ ?_⟩
    rw [heval y, heval 0]
    nlinarith [hy.1]

/-- Zero-power-penalty boundary regime ($\beta_i = 0$, $\alpha_i > 0$, $W > 0$, positive direct
link gain): peak transmit power $x = p^{\max}$ is the unique maximizer of base station `i`'s
payoff over $[0, p^{\max}]$ regardless of interfering base stations' nonnegative powers. -/
theorem isUniqueMaxOn_bsPayoff_pMax_of_beta_eq_zero [DecidableEq B]
    {α β : B → ℝ} {W : ℝ} {sched : B → U} {linkGain : U → B → ℝ} {noisePow : ℝ}
    {i : B} {p : B → ℝ} {pMax : ℝ}
    (hβ : β i = 0) (hα : 0 < α i) (hW : 0 < W) (hg_pos : 0 < linkGain (sched i) i)
    (hσ : 0 < noisePow) (hp : ∀ ℓ, 0 ≤ p ℓ) (hg : ∀ j ℓ, 0 ≤ linkGain j ℓ)
    (hpMax : 0 ≤ pMax) (x : ℝ) :
    (x ∈ Set.Icc 0 pMax ∧
      IsMaxOn (fun y ↦ bsPayoff α β W sched linkGain noisePow i (Function.update p i y))
        (Set.Icc 0 pMax) x) ↔ x = pMax := by
  rw [isMaxOn_iff]
  have hg_eq : 0 < equivChannelGain p linkGain noisePow (sched i) i :=
    equivChannelGain_pos hp hg hg_pos hσ
  have hαW : 0 < α i * W := mul_pos hα hW
  have hstrict : ∀ {y₁ y₂ : ℝ}, 0 ≤ y₁ → y₁ < y₂ →
      bsPayoff α β W sched linkGain noisePow i (Function.update p i y₁) <
        bsPayoff α β W sched linkGain noisePow i (Function.update p i y₂) := by
    intro y₁ y₂ hy₁ hlt
    simp only [bsPayoff_update_self, hβ, zero_mul, sub_zero]
    have hpos₁ : 0 < 1 + y₁ * equivChannelGain p linkGain noisePow (sched i) i := by
      nlinarith
    have harg_lt : 1 + y₁ * equivChannelGain p linkGain noisePow (sched i) i <
        1 + y₂ * equivChannelGain p linkGain noisePow (sched i) i := by
      nlinarith
    exact mul_lt_mul_of_pos_left (Real.log_lt_log hpos₁ harg_lt) hαW
  constructor
  · rintro ⟨hx, hmax⟩
    rcases hx.2.eq_or_lt with heq | hlt
    · exact heq
    · exact absurd (hmax pMax ⟨hpMax, le_rfl⟩) (not_le_of_gt (hstrict hx.1 hlt))
  · rintro rfl
    refine ⟨⟨hpMax, le_rfl⟩, fun y hy ↦ ?_⟩
    rcases hy.2.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hstrict hy.1 hlt).le

end Payoff

/-! ### Three-Dimensional Site-to-UE Euclidean Geometry and Receiver Thermal Noise -/

section GeometryAndNoise

/-- Three-dimensional Euclidean antenna position `(site 0, site 1, height)` of a base station
located at planar position `site : EuclideanSpace ℝ (Fin 2)` with antenna height `height`. -/
noncomputable def bsPos3D (site : EuclideanSpace ℝ (Fin 2)) (height : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[site 0, site 1, height]

/-- Unfolding equation for `bsPos3D`. -/
theorem bsPos3D_def (site : EuclideanSpace ℝ (Fin 2)) (height : ℝ) :
    bsPos3D site height = !₂[site 0, site 1, height] := by
  rfl

@[simp, grind =]
theorem bsPos3D_apply_zero (site : EuclideanSpace ℝ (Fin 2)) (height : ℝ) :
    bsPos3D site height 0 = site 0 := by
  rfl

@[simp, grind =]
theorem bsPos3D_apply_one (site : EuclideanSpace ℝ (Fin 2)) (height : ℝ) :
    bsPos3D site height 1 = site 1 := by
  rfl

@[simp, grind =]
theorem bsPos3D_apply_two (site : EuclideanSpace ℝ (Fin 2)) (height : ℝ) :
    bsPos3D site height 2 = height := by
  rfl

/-- Three-dimensional Euclidean antenna position `(site 0, site 1, 0)` of a ground-level user
equipment located at planar position `site : EuclideanSpace ℝ (Fin 2)` with zero antenna height. -/
noncomputable def uePos3D (site : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[site 0, site 1, 0]

/-- Unfolding equation for `uePos3D`. -/
theorem uePos3D_def (site : EuclideanSpace ℝ (Fin 2)) :
    uePos3D site = !₂[site 0, site 1, 0] := by
  rfl

theorem uePos3D_eq_bsPos3D_zero (site : EuclideanSpace ℝ (Fin 2)) :
    uePos3D site = bsPos3D site 0 := by
  rfl

@[simp, grind =]
theorem uePos3D_apply_zero (site : EuclideanSpace ℝ (Fin 2)) :
    uePos3D site 0 = site 0 := by
  rfl

@[simp, grind =]
theorem uePos3D_apply_one (site : EuclideanSpace ℝ (Fin 2)) :
    uePos3D site 1 = site 1 := by
  rfl

@[simp, grind =]
theorem uePos3D_apply_two (site : EuclideanSpace ℝ (Fin 2)) :
    uePos3D site 2 = 0 := by
  rfl

/-- Three-dimensional BS-to-UE Euclidean distance identity
$d_{j,i} = \sqrt{l^2 + \bar{d}_{j,i}^2}$, relating 3D antenna separation to BS antenna height `l`
and planar site separation `dist bsSite ueSite`. -/
theorem dist_bsPos3D_uePos3D (bsSite ueSite : EuclideanSpace ℝ (Fin 2)) (l : ℝ) :
    dist (bsPos3D bsSite l) (uePos3D ueSite) = Real.sqrt (l ^ 2 + dist bsSite ueSite ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three,
    bsPos3D_apply_zero, bsPos3D_apply_one, bsPos3D_apply_two,
    uePos3D_apply_zero, uePos3D_apply_one, uePos3D_apply_two,
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq l 0, sub_zero, sq_abs]
  congr 1
  ring

/-- Whenever the BS antenna height `l` is nonzero, the 3D BS-to-UE distance is strictly positive
for all planar site positions. -/
theorem dist_bsPos3D_uePos3D_pos (bsSite ueSite : EuclideanSpace ℝ (Fin 2)) {l : ℝ}
    (hl : l ≠ 0) :
    0 < dist (bsPos3D bsSite l) (uePos3D ueSite) := by
  rw [dist_bsPos3D_uePos3D]
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hl) (sq_nonneg _))

/-- Total receiver thermal noise power in dBm over bandwidth `W` (in Hz):
$\sigma^2\,(\mathrm{dBm}) = 10 \log_{10}(k_B T_0 \times 10^3) + \mathrm{NR} + 10 \log_{10} W$. -/
noncomputable def thermalNoiseDBm (kB T0 noiseFigureDB W : ℝ) : ℝ :=
  10 * Real.logb 10 (kB * T0 * 1000) + noiseFigureDB + 10 * Real.logb 10 W

/-- Unfolding equation for `thermalNoiseDBm`. -/
theorem thermalNoiseDBm_def (kB T0 noiseFigureDB W : ℝ) :
    thermalNoiseDBm kB T0 noiseFigureDB W =
      10 * Real.logb 10 (kB * T0 * 1000) + noiseFigureDB + 10 * Real.logb 10 W := by
  rfl

/-- Converting `thermalNoiseDBm` from dBm to linear Watts via $10^{(\sigma^2_{\mathrm{dBm}} - 30) /
10}$ recovers the physical noise power $k_B T_0 W \cdot 10^{\mathrm{NR}/10}$. -/
theorem rpow_thermalNoiseDBm_sub_thirty_div_ten {kB T0 W : ℝ} (hkB : 0 < kB) (hT0 : 0 < T0)
    (hW : 0 < W) (noiseFigureDB : ℝ) :
    (10 : ℝ) ^ ((thermalNoiseDBm kB T0 noiseFigureDB W - 30) / 10) =
      kB * T0 * W * (10 : ℝ) ^ (noiseFigureDB / 10) := by
  have hkT : 0 < kB * T0 := mul_pos hkB hT0
  have h1000 : (1000 : ℝ) = (10 : ℝ) ^ (3 : ℝ) := by norm_num
  have hlog1 : Real.logb 10 (kB * T0 * 1000) = Real.logb 10 (kB * T0) + 3 := by
    rw [Real.logb_mul hkT.ne' (by norm_num), h1000, Real.logb_rpow (by norm_num) (by norm_num)]
  have hexp : (thermalNoiseDBm kB T0 noiseFigureDB W - 30) / 10 =
      Real.logb 10 (kB * T0 * W) + noiseFigureDB / 10 := by
    rw [thermalNoiseDBm_def, hlog1, Real.logb_mul hkT.ne' hW.ne']
    ring
  rw [hexp, Real.rpow_add (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (mul_pos hkT hW)]

/-- The linear thermal noise power in Watts converted from `thermalNoiseDBm` is strictly
positive. -/
theorem rpow_thermalNoiseDBm_sub_thirty_div_ten_pos (kB T0 noiseFigureDB W : ℝ) :
    0 < (10 : ℝ) ^ ((thermalNoiseDBm kB T0 noiseFigureDB W - 30) / 10) := by
  exact Real.rpow_pos_of_pos (by norm_num) _

end GeometryAndNoise

end Papers.arxiv_2110_08704
