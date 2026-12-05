module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghana Bande, Akshayaa Magesh, Venugopal
   V. Veeravalli, "Dynamic Spectrum Access using Stochastic Multi-User Bandits",
   arXiv:2101.04388 (v1), https://arxiv.org/abs/2101.04388. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04388.DynamicRegret
public import Papers.arxiv_2101_04388.DynamicSchedule
public import Papers.arxiv_2101_04388.EpochSchedule
public import Papers.arxiv_2101_04388.SystemModel
import Mathlib.Tactic

/-!
# Epoch-Start Broadcast Execution of Algorithm 4 (Section III & Section V)

This module formalizes the epoch-start broadcast execution of Algorithm 4 (`ref.tex`, lines 104,
114, and 195–207) — where the active user count $K$ is broadcast at the beginning of each epoch
within a super-epoch — and proves that it coincides identically with `dynamicPolicyReward` on
every stationary super-epoch.

## Main declarations

* `Papers.«arxiv-2101.04388».broadcastEpochOffset` and
  `Papers.«arxiv-2101.04388».completedBroadcastEpochs`:
  within-super-epoch schedule when `K` is broadcast at the beginning of each epoch.
* `Papers.«arxiv-2101.04388».broadcastSampleSlot` and
  `Papers.«arxiv-2101.04388».broadcastEmpiricalMean`:
  cumulative empirical mean reward estimator across broadcast epochs.
* `Papers.«arxiv-2101.04388».epochBroadcastDynamicAction` and
  `Papers.«arxiv-2101.04388».epochBroadcastDynamicReward`:
  action profile and instantaneous stochastic reward of epoch-broadcast Algorithm 4.
* `Papers.«arxiv-2101.04388».epochBroadcastDynamicReward_eq_dynamicPolicyReward_of_stationary`:
  exact coincidence with `dynamicPolicyReward` on any stationary super-epoch.

## Source correspondence

* Section III (`ref.tex`, lines 104 and 114) and Section V (`ref.tex`, `\label{sec:dynm}`,
  Algorithm 4 `\label{sto:dyn}`, lines 195–207).
-/

public section

namespace Papers.arxiv_2101_04388

/-- Cumulative slot offset from super-epoch start `t₀` to the start of epoch `L` when the active
user count `K_seq` is broadcast at the beginning of each epoch (`ref.tex`, line 104). -/
def broadcastEpochOffset (K_seq : ℕ → ℕ) (M N S0 t₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 =>
    let off := broadcastEpochOffset K_seq M N S0 t₀ L
    off + (activeEstSlots (K_seq (t₀ + off)) M N S0 + 2 ^ (L + 1))

@[simp]
lemma broadcastEpochOffset_zero (K_seq : ℕ → ℕ) (M N S0 t₀ : ℕ) :
    broadcastEpochOffset K_seq M N S0 t₀ 0 = 0 := by rfl

lemma broadcastEpochOffset_succ (K_seq : ℕ → ℕ) (M N S0 t₀ L : ℕ) :
    broadcastEpochOffset K_seq M N S0 t₀ (L + 1) =
      broadcastEpochOffset K_seq M N S0 t₀ L +
        (activeEstSlots (K_seq (t₀ + broadcastEpochOffset K_seq M N S0 t₀ L)) M N S0 +
          2 ^ (L + 1)) := by rfl

lemma broadcastEpochOffset_strictMono (K_seq : ℕ → ℕ) (M N S0 t₀ : ℕ) :
    StrictMono (broadcastEpochOffset K_seq M N S0 t₀) := by
  refine strictMono_nat_of_lt_succ (fun L ↦ ?_)
  rw [broadcastEpochOffset_succ]
  have hpos : 0 < 2 ^ (L + 1) := Nat.two_pow_pos (L + 1)
  omega

lemma broadcastEpochOffset_mono (K_seq : ℕ → ℕ) (M N S0 t₀ : ℕ) :
    Monotone (broadcastEpochOffset K_seq M N S0 t₀) :=
  (broadcastEpochOffset_strictMono K_seq M N S0 t₀).monotone

private lemma le_broadcastEpochOffset (K_seq : ℕ → ℕ) (M N S0 t₀ L : ℕ) :
    L ≤ broadcastEpochOffset K_seq M N S0 t₀ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [broadcastEpochOffset_succ]
    have hpos : 0 < 2 ^ (L + 1) := Nat.two_pow_pos (L + 1)
    omega

/-- Number of completed broadcast epochs after `u = t - t₀` slots in the current super-epoch. -/
def completedBroadcastEpochs (K_seq : ℕ → ℕ) (M N S0 t₀ u : ℕ) : ℕ :=
  ((Finset.range (u + 1)).filter (fun L ↦ broadcastEpochOffset K_seq M N S0 t₀ L ≤ u)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos u), by simp⟩⟩

theorem broadcastEpochOffset_completed_le (K_seq : ℕ → ℕ) (M N S0 t₀ u : ℕ) :
    broadcastEpochOffset K_seq M N S0 t₀ (completedBroadcastEpochs K_seq M N S0 t₀ u) ≤ u := by
  have hmem := Finset.max'_mem
    ((Finset.range (u + 1)).filter (fun L ↦ broadcastEpochOffset K_seq M N S0 t₀ L ≤ u))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos u), by simp⟩⟩
  exact (Finset.mem_filter.mp hmem).2

theorem lt_broadcastEpochOffset_completed_succ (K_seq : ℕ → ℕ) (M N S0 t₀ u : ℕ) :
    u < broadcastEpochOffset K_seq M N S0 t₀
      (completedBroadcastEpochs K_seq M N S0 t₀ u + 1) := by
  by_contra hge
  push Not at hge
  set L := completedBroadcastEpochs K_seq M N S0 t₀ u
  have hL1 : L + 1 ≤ u := (le_broadcastEpochOffset K_seq M N S0 t₀ (L + 1)).trans hge
  have hmem : L + 1 ∈ (Finset.range (u + 1)).filter
      (fun k ↦ broadcastEpochOffset K_seq M N S0 t₀ k ≤ u) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
  have hle : L + 1 ≤ L := Finset.le_max' _ _ hmem
  omega

theorem completedBroadcastEpochs_eq_iff {K_seq : ℕ → ℕ} {M N S0 t₀ u L : ℕ} :
    completedBroadcastEpochs K_seq M N S0 t₀ u = L ↔
      broadcastEpochOffset K_seq M N S0 t₀ L ≤ u ∧
        u < broadcastEpochOffset K_seq M N S0 t₀ (L + 1) := by
  constructor
  · rintro rfl
    exact ⟨broadcastEpochOffset_completed_le K_seq M N S0 t₀ u,
      lt_broadcastEpochOffset_completed_succ K_seq M N S0 t₀ u⟩
  · rintro ⟨hle, hlt⟩
    set C := completedBroadcastEpochs K_seq M N S0 t₀ u
    have hC_le := broadcastEpochOffset_completed_le K_seq M N S0 t₀ u
    have hC_lt := lt_broadcastEpochOffset_completed_succ K_seq M N S0 t₀ u
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · have hMono : broadcastEpochOffset K_seq M N S0 t₀ (C + 1) ≤
          broadcastEpochOffset K_seq M N S0 t₀ L :=
        broadcastEpochOffset_mono K_seq M N S0 t₀ (by omega)
      dsimp only [C] at hMono
      omega
    · have hMono : broadcastEpochOffset K_seq M N S0 t₀ (L + 1) ≤
          broadcastEpochOffset K_seq M N S0 t₀ C :=
        broadcastEpochOffset_mono K_seq M N S0 t₀ (by omega)
      dsimp only [C] at hMono
      omega

theorem broadcastEpochOffset_eq_epochOffset_of_const
    {K_seq : ℕ → ℕ} {K M N S0 t₀ : ℕ} :
    ∀ L : ℕ,
      (∀ t, t₀ ≤ t → t < t₀ + epochOffset (activeEstSlots K M N S0) L → K_seq t = K) →
      broadcastEpochOffset K_seq M N S0 t₀ L = epochOffset (activeEstSlots K M N S0) L
  | 0, _ => by simp
  | L + 1, hConst => by
    have ih := broadcastEpochOffset_eq_epochOffset_of_const L (fun t ht1 ht2 ↦
      hConst t ht1 (lt_of_lt_of_le ht2 (Nat.add_le_add_left
        (epochOffset_mono (activeEstSlots K M N S0) (Nat.le_succ L)) t₀)))
    have hLt : epochOffset (activeEstSlots K M N S0) L <
        epochOffset (activeEstSlots K M N S0) (L + 1) :=
      epochOffset_strictMono (activeEstSlots K M N S0) (Nat.lt_succ_self L)
    have hKeq : K_seq (t₀ + broadcastEpochOffset K_seq M N S0 t₀ L) = K := by
      rw [ih]
      exact hConst _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hLt t₀)
    rw [broadcastEpochOffset_succ, hKeq, ih, epochOffset_succ]

/-- Sample slot index for cumulative estimation across epochs under epoch-broadcast Algorithm 4. -/
def broadcastSampleSlot (K_seq : ℕ → ℕ) (M N S0 t₀ blkIdx s : ℕ) : ℕ :=
  t₀ + broadcastEpochOffset K_seq M N S0 t₀ (s / S0) + (blkIdx * S0 + s % S0)

lemma broadcastSampleSlot_def (K_seq : ℕ → ℕ) (M N S0 t₀ blkIdx s : ℕ) :
    broadcastSampleSlot K_seq M N S0 t₀ blkIdx s =
      t₀ + broadcastEpochOffset K_seq M N S0 t₀ (s / S0) + (blkIdx * S0 + s % S0) := by rfl

/-- Cumulative empirical mean table formed under epoch-broadcast Algorithm 4 for broadcast user
count `Kb`. -/
noncomputable def broadcastEmpiricalMean {Ω : Type*} {M N : ℕ}
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (K_seq : ℕ → ℕ) (t₀ S0 Kb : ℕ) (hKb : Kb ≤ M * N)
    (j : Fin Kb) (ℓ : ℕ) (ω : Ω) (m : Fin M) (n : ℕ) : ℝ :=
  if hn : 1 ≤ n ∧ n ≤ min N Kb then
    let nFin : Fin (min N Kb) := ⟨n - 1, by omega⟩
    let blk := (userEstBlockIdx (M := M) (N := N) j m nFin).1
    empiricalMeanReward
      (fun s ω' ↦ Y (broadcastSampleSlot K_seq M N S0 t₀ blk s) (Fin.castLE hKb j) m n ω')
      (ℓ * S0) ω
  else 0

lemma broadcastEmpiricalMean_def {Ω : Type*} {M N : ℕ}
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (K_seq : ℕ → ℕ) (t₀ S0 Kb : ℕ) (hKb : Kb ≤ M * N)
    (j : Fin Kb) (ℓ : ℕ) (ω : Ω) (m : Fin M) (n : ℕ) :
    broadcastEmpiricalMean Y K_seq t₀ S0 Kb hKb j ℓ ω m n =
      if hn : 1 ≤ n ∧ n ≤ min N Kb then
        let nFin : Fin (min N Kb) := ⟨n - 1, by omega⟩
        let blk := (userEstBlockIdx (M := M) (N := N) j m nFin).1
        empiricalMeanReward
          (fun s ω' ↦ Y (broadcastSampleSlot K_seq M N S0 t₀ blk s) (Fin.castLE hKb j) m n ω')
          (ℓ * S0) ω
      else 0 := by rfl

private noncomputable def epochStepForBroadcast {M N : ℕ}
    (μHat : Fin M → ℕ → ℝ) (Kb : ℕ) (hKb : Kb ≤ M * N)
    (S0 Tx : ℕ) (hM : 2 ≤ M) (hS0 : 1 ≤ S0) (v : ℕ) (jB : Fin Kb) : Fin M :=
  let estSlots := activeEstSlots Kb M N S0
  if hv : v < estSlots then
    let q : Fin (activeEstBlocks Kb M N).length :=
      ⟨v / S0,
        (Nat.div_lt_iff_lt_mul hS0).mpr (by simpa [estSlots, activeEstSlots_def] using hv)⟩
    let blk := (activeEstBlocks Kb M N)[q.1]
    estimationGroupActionProfile hM (Nat.succ_pos _)
      ((Nat.succ_le_of_lt blk.1.2).trans (Nat.min_le_right N Kb)) blk.2.1 blk.2.2 jB
  else
    let kHat := chooseOptimalConfig (N := N) μHat hKb
    have hkSum : ∑ m : Fin M, kHat m = Kb :=
      (isOptimalConfig_chooseOptimalConfig (N := N) μHat hKb).isFeasibleConfig.sum_eq
    roundRobinProfile (orderedActionProfile kHat hkSum) Tx (v - estSlots) jB

/-- Action profile executed at slot `t` under Algorithm 4 when `K` is broadcast at the start of
each epoch (`ref.tex`, lines 104, 114, and 195–207): within the super-epoch starting at `t₀`,
epoch `mEp` uses the broadcast user count `Kb = K_seq (t₀ + off)`. Users with ID `j < Kb` execute
the Algorithm 1–3 schedule for `Kb` users; any newly arrived user with `j ≥ Kb` waits on channel
`0` until the next epoch broadcast. -/
noncomputable def epochBroadcastDynamicAction {Ω : Type*} {M N : ℕ}
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (K_seq : ℕ → ℕ) (hK_seq : ∀ t, K_seq t ≤ M * N)
    (τNat S0 Tx : ℕ) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    (t : ℕ) (ω : Ω) (j : Fin (K_seq t)) : Fin M :=
  let t₀ := superEpochOffsetNat τNat (completedSuperEpochs τNat t)
  let u := t - t₀
  let mEp := completedBroadcastEpochs K_seq M N S0 t₀ u
  let off := broadcastEpochOffset K_seq M N S0 t₀ mEp
  let Kb := K_seq (t₀ + off)
  if hj : j.1 < Kb then
    let jB : Fin Kb := ⟨j.1, hj⟩
    let μHat := broadcastEmpiricalMean Y K_seq t₀ S0 Kb (hK_seq (t₀ + off)) jB (mEp + 1) ω
    epochStepForBroadcast μHat Kb (hK_seq (t₀ + off)) S0 Tx hM hS0 (u - off) jB
  else
    ⟨0, by omega⟩

lemma epochBroadcastDynamicAction_def {Ω : Type*} {M N : ℕ}
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (K_seq : ℕ → ℕ) (hK_seq : ∀ t, K_seq t ≤ M * N)
    (τNat S0 Tx : ℕ) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    (t : ℕ) (ω : Ω) (j : Fin (K_seq t)) :
    epochBroadcastDynamicAction Y K_seq hK_seq τNat S0 Tx hM hS0 t ω j =
      let t₀ := superEpochOffsetNat τNat (completedSuperEpochs τNat t)
      let u := t - t₀
      let mEp := completedBroadcastEpochs K_seq M N S0 t₀ u
      let off := broadcastEpochOffset K_seq M N S0 t₀ mEp
      let Kb := K_seq (t₀ + off)
      if hj : j.1 < Kb then
        let jB : Fin Kb := ⟨j.1, hj⟩
        let μHat := broadcastEmpiricalMean Y K_seq t₀ S0 Kb (hK_seq (t₀ + off)) jB (mEp + 1) ω
        let estSlots := activeEstSlots Kb M N S0
        let v := u - off
        if hv : v < estSlots then
          let q : Fin (activeEstBlocks Kb M N).length :=
            ⟨v / S0,
              (Nat.div_lt_iff_lt_mul hS0).mpr (by simpa [estSlots, activeEstSlots_def] using hv)⟩
          let blk := (activeEstBlocks Kb M N)[q.1]
          estimationGroupActionProfile hM (Nat.succ_pos _)
            ((Nat.succ_le_of_lt blk.1.2).trans (Nat.min_le_right N Kb)) blk.2.1 blk.2.2 jB
        else
          let kHat := chooseOptimalConfig (N := N) μHat (hK_seq (t₀ + off))
          have hkSum : ∑ m : Fin M, kHat m = Kb :=
            (isOptimalConfig_chooseOptimalConfig (N := N) μHat
              (hK_seq (t₀ + off))).isFeasibleConfig.sum_eq
          roundRobinProfile (orderedActionProfile kHat hkSum) Tx (v - estSlots) jB
      else
        ⟨0, by omega⟩ := by rfl

/-- Instantaneous stochastic reward received by user `j` at slot `t` under
`epochBroadcastDynamicAction` in environment `Y`. -/
noncomputable def epochBroadcastDynamicReward {Ω : Type*} {M N : ℕ}
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (K_seq : ℕ → ℕ) (hK_seq : ∀ t, K_seq t ≤ M * N)
    (τNat S0 Tx : ℕ) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    (t : ℕ) (j : Fin (K_seq t)) (ω : Ω) : ℝ :=
  let act := epochBroadcastDynamicAction Y K_seq hK_seq τNat S0 Tx hM hS0 t ω
  Y t (Fin.castLE (hK_seq t) j) (act j) (channelOccupancy act (act j)) ω

lemma epochBroadcastDynamicReward_def {Ω : Type*} {M N : ℕ}
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    (K_seq : ℕ → ℕ) (hK_seq : ∀ t, K_seq t ≤ M * N)
    (τNat S0 Tx : ℕ) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    (t : ℕ) (j : Fin (K_seq t)) (ω : Ω) :
    epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0 t j ω =
      let act := epochBroadcastDynamicAction Y K_seq hK_seq τNat S0 Tx hM hS0 t ω
      Y t (Fin.castLE (hK_seq t) j) (act j) (channelOccupancy act (act j)) ω := by rfl

private lemma epochStepForBroadcast_cast {M N : ℕ}
    {μHat₁ μHat₂ : Fin M → ℕ → ℝ} (hμ : μHat₁ = μHat₂)
    {K₁ K₂ : ℕ} (hK : K₁ = K₂) (hK₁ : K₁ ≤ M * N) (hK₂ : K₂ ≤ M * N)
    (S0 Tx : ℕ) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    {v₁ v₂ : ℕ} (hv : v₁ = v₂) {j₁ : Fin K₁} {j₂ : Fin K₂} (hj : j₁.1 = j₂.1) :
    epochStepForBroadcast μHat₁ K₁ hK₁ S0 Tx hM hS0 v₁ j₁ =
      epochStepForBroadcast μHat₂ K₂ hK₂ S0 Tx hM hS0 v₂ j₂ := by
  subst hμ; subst hK; subst hv
  have hj_eq : j₁ = j₂ := Fin.ext hj
  subst hj_eq
  rfl

/-- **Exact stationary coincidence**: on any stationary super-epoch $i \ge 1$ where $K_t$ is
constant on `superEpochSlotsSet τNat i`, `epochBroadcastDynamicReward` coincides identically with
`dynamicPolicyReward`. -/
theorem epochBroadcastDynamicReward_eq_dynamicPolicyReward_of_stationary
    {Ω : Type*} {M N : ℕ}
    (Y : ℕ → Fin (M * N) → Fin M → ℕ → Ω → ℝ)
    {K_seq : ℕ → ℕ} (hK_seq : ∀ t, K_seq t ≤ M * N)
    (τNat S0 Tx i : ℕ) (hi : 1 ≤ i) (hτ : 1 ≤ τNat) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    {K_i : ℕ} (hStat : ∀ s ∈ superEpochSlotsSet τNat i, K_seq s = K_i)
    {t : ℕ} (ht : t ∈ superEpochSlotsSet τNat i) (j : Fin (K_seq t)) (ω : Ω) :
    epochBroadcastDynamicReward Y K_seq hK_seq τNat S0 Tx hM hS0 t j ω =
      dynamicPolicyReward Y K_seq hK_seq τNat S0 Tx hM hS0 t j ω := by
  have hComp : completedSuperEpochs τNat t = i - 1 :=
    completedSuperEpochs_eq_of_mem_superEpochSlotsSet hτ hi ht
  set t₀ := superEpochOffsetNat τNat (i - 1)
  have htIco : t ∈ Finset.Ico t₀ (superEpochOffsetNat τNat i) := by
    rwa [superEpochSlotsSet_def] at ht
  rcases Finset.mem_Ico.mp htIco with ⟨ht₀_le, ht_lt_end⟩
  have hKt : K_seq t = K_i := hStat t ht
  set estSlots := activeEstSlots K_i M N S0
  set u := t - t₀
  set mEp := completedEpochs estSlots u
  have hOff_u : epochOffset estSlots mEp ≤ u := epochOffset_completedEpochs_le estSlots u
  have hu_lt_next : u < epochOffset estSlots (mEp + 1) :=
    lt_epochOffset_completedEpochs_succ estSlots u
  have hConstUpToM : ∀ s, t₀ ≤ s → s < t₀ + epochOffset estSlots mEp → K_seq s = K_i := by
    intro s hs1 hs2
    refine hStat s ?_
    rw [superEpochSlotsSet_def, Finset.mem_Ico]
    exact ⟨hs1, by omega⟩
  have hOffM : broadcastEpochOffset K_seq M N S0 t₀ mEp = epochOffset estSlots mEp :=
    broadcastEpochOffset_eq_epochOffset_of_const mEp hConstUpToM
  have hKb : K_seq (t₀ + broadcastEpochOffset K_seq M N S0 t₀ mEp) = K_i := by
    rw [hOffM]
    refine hStat _ ?_
    rw [superEpochSlotsSet_def, Finset.mem_Ico]
    exact ⟨Nat.le_add_right _ _, by omega⟩
  have hOffSucc : broadcastEpochOffset K_seq M N S0 t₀ (mEp + 1) =
      epochOffset estSlots (mEp + 1) := by
    rw [broadcastEpochOffset_succ, hKb, hOffM, epochOffset_succ]
  have hmB : completedBroadcastEpochs K_seq M N S0 t₀ u = mEp := by
    rw [completedBroadcastEpochs_eq_iff, hOffM, hOffSucc]
    exact ⟨hOff_u, hu_lt_next⟩
  have hActEq : epochBroadcastDynamicAction Y K_seq hK_seq τNat S0 Tx hM hS0 t ω =
      decentralizedPolicyAction (restrictUserRewards (hK_seq t) Y) t₀ N S0 Tx
        (hK_seq t) hM hS0 t ω := by
    ext j'
    have hj_lt : j'.1 < K_seq (t₀ + broadcastEpochOffset K_seq M N S0 t₀
        (completedBroadcastEpochs K_seq M N S0 t₀ u)) := by
      have := j'.2
      change j'.1 < K_seq t at this
      rw [hmB, hKb]
      omega
    let jB_cur : Fin (K_seq (t₀ + broadcastEpochOffset K_seq M N S0 t₀
        (completedBroadcastEpochs K_seq M N S0 t₀ u))) := ⟨j'.1, hj_lt⟩
    have hLhs : epochBroadcastDynamicAction Y K_seq hK_seq τNat S0 Tx hM hS0 t ω j' =
        epochStepForBroadcast
          (broadcastEmpiricalMean Y K_seq t₀ S0
            (K_seq (t₀ + broadcastEpochOffset K_seq M N S0 t₀
              (completedBroadcastEpochs K_seq M N S0 t₀ u)))
            (hK_seq _) jB_cur
            (completedBroadcastEpochs K_seq M N S0 t₀ u + 1) ω)
          (K_seq (t₀ + broadcastEpochOffset K_seq M N S0 t₀
            (completedBroadcastEpochs K_seq M N S0 t₀ u)))
          (hK_seq _) S0 Tx hM hS0
          (u - broadcastEpochOffset K_seq M N S0 t₀
            (completedBroadcastEpochs K_seq M N S0 t₀ u))
          jB_cur := by
      have hGen : ∀ s : ℕ, s = t₀ →
          (if hj : j'.1 < K_seq (s + broadcastEpochOffset K_seq M N S0 s
              (completedBroadcastEpochs K_seq M N S0 s (t - s))) then
            epochStepForBroadcast
              (broadcastEmpiricalMean Y K_seq s S0
                (K_seq (s + broadcastEpochOffset K_seq M N S0 s
                  (completedBroadcastEpochs K_seq M N S0 s (t - s))))
                (hK_seq _) ⟨j'.1, hj⟩
                (completedBroadcastEpochs K_seq M N S0 s (t - s) + 1) ω)
              (K_seq (s + broadcastEpochOffset K_seq M N S0 s
                (completedBroadcastEpochs K_seq M N S0 s (t - s))))
              (hK_seq _) S0 Tx hM hS0
              (t - s - broadcastEpochOffset K_seq M N S0 s
                (completedBroadcastEpochs K_seq M N S0 s (t - s)))
              ⟨j'.1, hj⟩
          else ⟨0, by omega⟩) =
          epochStepForBroadcast
            (broadcastEmpiricalMean Y K_seq t₀ S0
              (K_seq (t₀ + broadcastEpochOffset K_seq M N S0 t₀
                (completedBroadcastEpochs K_seq M N S0 t₀ u)))
              (hK_seq _) jB_cur
              (completedBroadcastEpochs K_seq M N S0 t₀ u + 1) ω)
            (K_seq (t₀ + broadcastEpochOffset K_seq M N S0 t₀
              (completedBroadcastEpochs K_seq M N S0 t₀ u)))
            (hK_seq _) S0 Tx hM hS0
            (u - broadcastEpochOffset K_seq M N S0 t₀
              (completedBroadcastEpochs K_seq M N S0 t₀ u))
            jB_cur := by
        rintro s rfl
        split_ifs with hj
        · rfl
        · exact False.elim (hj hj_lt)
      exact hGen (superEpochOffsetNat τNat (completedSuperEpochs τNat t))
        (by rw [hComp])
    have hRhs : decentralizedPolicyAction (restrictUserRewards (hK_seq t) Y) t₀ N S0 Tx
          (hK_seq t) hM hS0 t ω j' =
        epochStepForBroadcast
          (policyEmpiricalMean (restrictUserRewards (hK_seq t) Y) t₀ N S0 j'
            (completedEpochs (activeEstSlots (K_seq t) M N S0) u + 1) ω)
          (K_seq t) (hK_seq t) S0 Tx hM hS0
          (u - epochOffset (activeEstSlots (K_seq t) M N S0)
            (completedEpochs (activeEstSlots (K_seq t) M N S0) u)) j' := by
      rw [decentralizedPolicyAction_def]
      rfl
    rw [hLhs, hRhs]
    have hK_align : K_seq (t₀ + broadcastEpochOffset K_seq M N S0 t₀
        (completedBroadcastEpochs K_seq M N S0 t₀ u)) = K_seq t := by
      rw [hmB, hKb, hKt]
    have hm_align : completedEpochs (activeEstSlots (K_seq t) M N S0) u = mEp := by
      rw [hKt]
    have hv_align : u - broadcastEpochOffset K_seq M N S0 t₀
        (completedBroadcastEpochs K_seq M N S0 t₀ u) =
        u - epochOffset (activeEstSlots (K_seq t) M N S0)
          (completedEpochs (activeEstSlots (K_seq t) M N S0) u) := by
      rw [hmB, hOffM, hm_align, hKt]
    have hj_val : jB_cur.1 = j'.1 := rfl
    refine congrArg Fin.val (epochStepForBroadcast_cast (j₁ := jB_cur) (j₂ := j') ?_ hK_align
      (hK_seq _) (hK_seq t) S0 Tx hM hS0 hv_align hj_val)
    ext m n
    rw [broadcastEmpiricalMean_def, policyEmpiricalMean_def]
    have hMinEq : min N (K_seq (t₀ + broadcastEpochOffset K_seq M N S0 t₀
        (completedBroadcastEpochs K_seq M N S0 t₀ u))) = min N (K_seq t) := by
      rw [hK_align]
    by_cases hnR : 1 ≤ n ∧ n ≤ min N (K_seq t)
    · have hnL : 1 ≤ n ∧ n ≤ min N (K_seq (t₀ + broadcastEpochOffset K_seq M N S0 t₀
          (completedBroadcastEpochs K_seq M N S0 t₀ u))) := hMinEq ▸ hnR
      simp only [hnL, hnR]
      have hBlkEq : ∀ (K₁ K₂ : ℕ) (hEq : K₁ = K₂) (x₁ : Fin K₁) (x₂ : Fin K₂)
          (hx : x₁.1 = x₂.1) (n₁ : Fin (min N K₁)) (n₂ : Fin (min N K₂))
          (hn_val : n₁.1 = n₂.1),
          (userEstBlockIdx (M := M) (N := N) x₁ m n₁).1 =
            (userEstBlockIdx (M := M) (N := N) x₂ m n₂).1 := by
        rintro K₁ _ rfl x₁ x₂ hx n₁ n₂ hn_val
        cases Fin.ext hx; cases Fin.ext hn_val; rfl
      have hBlk := hBlkEq _ _ hK_align jB_cur j' rfl ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ rfl
      let g₁ : ℕ → Ω → ℝ := fun s ω' ↦
        Y (broadcastSampleSlot K_seq M N S0 t₀
          (userEstBlockIdx (M := M) (N := N) jB_cur m ⟨n - 1, by omega⟩).1 s)
          (Fin.castLE (hK_seq _) jB_cur) m n ω'
      let g₂ : ℕ → Ω → ℝ := fun s ω' ↦
        restrictUserRewards (hK_seq t) Y
          (policySampleSlot t₀ (activeEstSlots (K_seq t) M N S0)
            (userEstBlockIdx (M := M) (N := N) j' m ⟨n - 1, by omega⟩).1 S0 s) j' m n ω'
      have hCntL : (completedBroadcastEpochs K_seq M N S0 t₀ u + 1) * S0 = (mEp + 1) * S0 := by
        rw [hmB]
      have hCntR : (completedEpochs (activeEstSlots (K_seq t) M N S0) u + 1) * S0 =
          (mEp + 1) * S0 := by
        rw [hm_align]
      refine (congrArg (fun S ↦ empiricalMeanReward g₁ S ω) hCntL).trans
        (Eq.trans ?_ (congrArg (fun S ↦ empiricalMeanReward g₂ S ω) hCntR).symm)
      rw [empiricalMeanReward_def, empiricalMeanReward_def]
      congr 1
      refine Finset.sum_congr rfl (fun s hs ↦ ?_)
      have hs_lt : s < (mEp + 1) * S0 := Finset.mem_range.mp hs
      have hdiv_le : s / S0 ≤ mEp := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hS0).mpr hs_lt)
      have hOffDiv : broadcastEpochOffset K_seq M N S0 t₀ (s / S0) =
          epochOffset (activeEstSlots (K_seq t) M N S0) (s / S0) := by
        rw [hKt]
        exact broadcastEpochOffset_eq_epochOffset_of_const (s / S0) (fun q hq1 hq2 ↦
          hConstUpToM q hq1 (lt_of_lt_of_le hq2
            (Nat.add_le_add_left (epochOffset_mono estSlots hdiv_le) t₀)))
      have hSlotEq : broadcastSampleSlot K_seq M N S0 t₀
            (userEstBlockIdx (M := M) (N := N) jB_cur m ⟨n - 1, by omega⟩).1 s =
          policySampleSlot t₀ (activeEstSlots (K_seq t) M N S0)
            (userEstBlockIdx (M := M) (N := N) j' m ⟨n - 1, by omega⟩).1 S0 s := by
        rw [broadcastSampleSlot_def, policySampleSlot_def, hOffDiv, hBlk]
      have hFinEq : Fin.castLE (hK_seq _) jB_cur = Fin.castLE (hK_seq t) j' := by ext; rfl
      dsimp only [g₁, g₂]
      rw [restrictUserRewards_def, hSlotEq, hFinEq]
    · have hnL : ¬(1 ≤ n ∧ n ≤ min N (K_seq (t₀ + broadcastEpochOffset K_seq M N S0 t₀
          (completedBroadcastEpochs K_seq M N S0 t₀ u)))) := fun h ↦ hnR (hMinEq ▸ h)
      simp only [hnL, hnR, ↓reduceDIte]
  rw [epochBroadcastDynamicReward_def, dynamicPolicyReward_def, decentralizedPolicyReward_def,
    restrictUserRewards_def]
  simp only [hComp]
  change Y t (Fin.castLE (hK_seq t) j)
      (epochBroadcastDynamicAction Y K_seq hK_seq τNat S0 Tx hM hS0 t ω j)
      (channelOccupancy (epochBroadcastDynamicAction Y K_seq hK_seq τNat S0 Tx hM hS0 t ω)
        (epochBroadcastDynamicAction Y K_seq hK_seq τNat S0 Tx hM hS0 t ω j)) ω =
    Y t (Fin.castLE (hK_seq t) j)
      (decentralizedPolicyAction (restrictUserRewards (hK_seq t) Y) t₀ N S0 Tx
        (hK_seq t) hM hS0 t ω j)
      (channelOccupancy
        (decentralizedPolicyAction (restrictUserRewards (hK_seq t) Y) t₀ N S0 Tx
          (hK_seq t) hM hS0 t ω)
        (decentralizedPolicyAction (restrictUserRewards (hK_seq t) Y) t₀ N S0 Tx
          (hK_seq t) hM hS0 t ω j)) ω
  rw [hActEq]

end Papers.arxiv_2101_04388
