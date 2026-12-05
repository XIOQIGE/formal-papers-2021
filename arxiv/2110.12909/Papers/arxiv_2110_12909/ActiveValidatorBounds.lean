module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Cassez, Joanne Fuller, Aditya
   Asgaonkar, "Formal Verification of the Ethereum 2.0 Beacon Chain", arXiv:2110.12909,
   https://arxiv.org/abs/2110.12909. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2110_12909.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Active Validator Bounds and Committee Out-of-Bounds Analysis (`arXiv:2110.12909`, §4.1)

This module formalizes the committee computation, swap-or-not validator shuffling,
`get_attesting_indices` (Listing `algo-get_att`, `main.tex:937-951`), and the exact three-regime
active-validator threshold theorem uncovered in Section 4.1 (`sec-array-out-of-bounds`,
`main.tex:900-1026`).

## Main definitions

* `ShuffleOracle`, `shuffleRoundPerm`, `computeShuffledPerm`: Phase 0 swap-or-not shuffling
  network, proved to form a permutation `Equiv.Perm (Fin n)`.
* `getCommitteeCountPerSlot`, `committeeSliceLength`, `computeCommittee`, `getBeaconCommittee`:
  Phase 0 Beacon Chain committee slicing and assignment.
* `getAttestingIndicesChecked`: checked execution of Listing `algo-get_att` returning
  `Except TransitionError (Finset ℕ)`.

## Main results

* `committeeSliceLength_eq_div_add`: exact closed form for balanced floored-division slices.
* `card_committeeSliceLength_eq_div_add_one`: exact count of larger slices in an epoch.
* `committeeLength_le_max_of_le` (`V ≤ 4,194,304`),
  `exists_committeeLength_gt_max_of_between` & `exists_committeeLength_le_max_of_between`
  (`4,194,304 < V < 4,196,352`), and `committeeLength_gt_max_of_ge` (`4,196,352 ≤ V`): the exact
  three-regime theorem of Section 4.1 (`main.tex:955-969`).
* `getAttestingIndices_no_oob_of_le`, `getAttestingIndices_exists_oob_of_between`,
  `getAttestingIndices_always_oob_of_ge`: end-to-end array-out-of-bounds characterization for
  `get_attesting_indices`.
-/

public section

namespace Papers.arxiv_2110_12909

universe u v

/-! ## Swap-or-not validator shuffling (`compute_shuffled_index`) -/

/-- Cryptographic hash oracle driving the Phase 0 swap-or-not shuffling network. -/
structure ShuffleOracle (Seed : Type u) where
  /-- Round pivot value derived from the epoch seed and round index. -/
  pivot : Seed → ℕ → ℕ
  /-- Swap decision bit derived from the epoch seed, round index, and canonical pair position. -/
  swapBit : Seed → ℕ → ℕ → Bool

/-- Modular reflection `(pivot % n + n - i) % n` used in each swap-or-not round. -/
@[expose] def shuffleFlip (n pivot i : ℕ) : ℕ :=
  (pivot % n + n - i) % n

/-- `shuffleFlip` stays strictly below `n` when `0 < n`. -/
theorem shuffleFlip_lt {n : ℕ} (hn : 0 < n) (pivot i : ℕ) :
    shuffleFlip n pivot i < n :=
  Nat.mod_lt _ hn

/-- `shuffleFlip` is an involution on `{0, ..., n - 1}`. -/
theorem shuffleFlip_involutive {n : ℕ} (pivot : ℕ) {i : ℕ} (hi : i < n) :
    shuffleFlip n pivot (shuffleFlip n pivot i) = i := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hp : pivot % n < n := Nat.mod_lt _ hn
  unfold shuffleFlip
  by_cases h : i ≤ pivot % n
  · have h1 : (pivot % n + n - i) % n = pivot % n - i := by
      have : pivot % n + n - i = (pivot % n - i) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : pivot % n + n - (pivot % n - i) = i + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have h1 : (pivot % n + n - i) % n = pivot % n + n - i :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : pivot % n + n - (pivot % n + n - i) = i := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

/-- Single round of Phase 0 swap-or-not shuffling on `Fin n`. -/
def shuffleRoundFun {Seed : Type u} (oracle : ShuffleOracle Seed) (seed : Seed)
    (round : ℕ) {n : ℕ} (i : Fin n) : Fin n :=
  let flip := shuffleFlip n (oracle.pivot seed round) i.val
  let pos := max i.val flip
  if oracle.swapBit seed round pos then
    ⟨flip, shuffleFlip_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) _ _⟩
  else
    i

/-- Every swap-or-not round is an involution on `Fin n`. -/
theorem shuffleRoundFun_involutive {Seed : Type u} (oracle : ShuffleOracle Seed) (seed : Seed)
    (round n : ℕ) :
    Function.Involutive (shuffleRoundFun oracle seed round (n := n)) := by
  intro i
  dsimp only [shuffleRoundFun]
  set p := oracle.pivot seed round
  set flip := shuffleFlip n p i.val
  have hflip : shuffleFlip n p flip = i.val := shuffleFlip_involutive p i.isLt
  by_cases hb : oracle.swapBit seed round (max i.val flip) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
    have hmax : max flip (shuffleFlip n p flip) = max i.val flip := by
      rw [hflip, max_comm]
    rw [hmax, ite_eq_left_of_eq_true _ _ (eq_true hb)]
    exact Fin.ext hflip
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hb),
      ite_eq_right_of_eq_false _ _ (eq_false hb)]

/-- Single swap-or-not round packaged as a permutation `Equiv.Perm (Fin n)`. -/
def shuffleRoundPerm {Seed : Type u} (oracle : ShuffleOracle Seed) (seed : Seed)
    (round n : ℕ) : Equiv.Perm (Fin n) :=
  (shuffleRoundFun_involutive oracle seed round n).toPerm

/-- Forward multi-round swap-or-not shuffling on `Fin n` (`compute_shuffled_index`). -/
def computeShuffledFun {Seed : Type u} (oracle : ShuffleOracle Seed) (seed : Seed) :
    (rounds : ℕ) → {n : ℕ} → Fin n → Fin n
  | 0, _, i => i
  | rounds + 1, _, i => shuffleRoundFun oracle seed rounds (computeShuffledFun oracle seed rounds i)

/-- Inverse multi-round swap-or-not shuffling on `Fin n` (applies the involutions in reverse). -/
def computeShuffledInvFun {Seed : Type u} (oracle : ShuffleOracle Seed) (seed : Seed) :
    (rounds : ℕ) → {n : ℕ} → Fin n → Fin n
  | 0, _, i => i
  | rounds + 1, _, i =>
      computeShuffledInvFun oracle seed rounds (shuffleRoundFun oracle seed rounds i)

private theorem computeShuffled_leftInv {Seed : Type u} (oracle : ShuffleOracle Seed)
    (seed : Seed) (rounds n : ℕ) :
    Function.LeftInverse (computeShuffledInvFun oracle seed rounds (n := n))
      (computeShuffledFun oracle seed rounds (n := n)) := by
  induction rounds with
  | zero => intro i; rfl
  | succ r ih =>
    intro i
    change computeShuffledInvFun oracle seed r
      (shuffleRoundFun oracle seed r (shuffleRoundFun oracle seed r
        (computeShuffledFun oracle seed r i))) = i
    rw [shuffleRoundFun_involutive oracle seed r n, ih]

private theorem computeShuffled_rightInv {Seed : Type u} (oracle : ShuffleOracle Seed)
    (seed : Seed) (rounds n : ℕ) :
    Function.RightInverse (computeShuffledInvFun oracle seed rounds (n := n))
      (computeShuffledFun oracle seed rounds (n := n)) := by
  induction rounds with
  | zero => intro i; rfl
  | succ r ih =>
    intro i
    change shuffleRoundFun oracle seed r
      (computeShuffledFun oracle seed r
        (computeShuffledInvFun oracle seed r (shuffleRoundFun oracle seed r i))) = i
    rw [ih, shuffleRoundFun_involutive oracle seed r n]

/-- Multi-round Phase 0 swap-or-not shuffling permutation (`compute_shuffled_index`). -/
def computeShuffledPerm {Seed : Type u} (oracle : ShuffleOracle Seed) (seed : Seed)
    (rounds n : ℕ) : Equiv.Perm (Fin n) where
  toFun := computeShuffledFun oracle seed rounds
  invFun := computeShuffledInvFun oracle seed rounds
  left_inv := computeShuffled_leftInv oracle seed rounds n
  right_inv := computeShuffled_rightInv oracle seed rounds n

/-! ## Balanced floored-division committee slicing -/

/-- Starting index `(V * index) / count` of slice `index` among `count` slices of `V` items. -/
@[expose] def committeeSliceStart (V index count : ℕ) : ℕ :=
  (V * index) / count

/-- Ending index `(V * (index + 1)) / count` of slice `index` among `count` slices. -/
@[expose] def committeeSliceEnd (V index count : ℕ) : ℕ :=
  (V * (index + 1)) / count

/-- Length `end - start` of slice `index` among `count` committees partitioning `V` validators. -/
@[expose] def committeeSliceLength (V index count : ℕ) : ℕ :=
  committeeSliceEnd V index count - committeeSliceStart V index count

/-- Slice start never exceeds slice end. -/
theorem committeeSliceStart_le_end (V index count : ℕ) :
    committeeSliceStart V index count ≤ committeeSliceEnd V index count :=
  Nat.div_le_div_right (Nat.mul_le_mul_left V (Nat.le_succ index))

/-- Slice end never exceeds `V` when `index < count`. -/
theorem committeeSliceEnd_le {V index count : ℕ} (hcount : 0 < count) (hidx : index < count) :
    committeeSliceEnd V index count ≤ V := by
  unfold committeeSliceEnd
  have hmul : V * (index + 1) ≤ V * count := Nat.mul_le_mul_left V hidx
  have hdiv : (V * (index + 1)) / count ≤ (V * count) / count := Nat.div_le_div_right hmul
  simpa [Nat.mul_div_cancel V hcount] using hdiv

private theorem committeeSlicePos_lt {V index count j : ℕ} (hcount : 0 < count)
    (hidx : index < count) (hj : j < committeeSliceLength V index count) :
    committeeSliceStart V index count + j < V := by
  have hend := committeeSliceEnd_le (V := V) hcount hidx
  have hstart := committeeSliceStart_le_end V index count
  unfold committeeSliceLength at hj
  omega

/-- Exact closed form for `committeeSliceLength`: each slice has size `V / count` or
`V / count + 1`, with the `+ 1` determined by modular carry `(V % count) * index % count + V % count
≥ count`. -/
theorem committeeSliceLength_eq_div_add {V index count : ℕ} (hcount : 0 < count) :
    committeeSliceLength V index count =
      V / count + if count ≤ (V % count) * index % count + V % count then 1 else 0 := by
  set q := V / count
  set r := V % count
  have hV : V = count * q + r := (Nat.div_add_mod V count).symm
  have hr : r < count := Nat.mod_lt V hcount
  set a := (r * index) / count
  set b := (r * index) % count
  have hrk : r * index = count * a + b := (Nat.div_add_mod (r * index) count).symm
  have hb : b < count := Nat.mod_lt (r * index) hcount
  have hstart_eq : V * index = count * (q * index + a) + b := by
    calc
      V * index = (count * q + r) * index := by rw [hV]
      _ = count * (q * index) + r * index := by ring
      _ = count * (q * index) + (count * a + b) := by rw [hrk]
      _ = count * (q * index + a) + b := by ring
  have hstart : committeeSliceStart V index count = q * index + a := by
    unfold committeeSliceStart
    rw [hstart_eq, Nat.mul_add_div hcount, Nat.div_eq_of_lt hb, Nat.add_zero]
  have hend_eq : V * (index + 1) = count * (q * (index + 1) + a) + (b + r) := by
    calc
      V * (index + 1) = (count * q + r) * (index + 1) := by rw [hV]
      _ = count * (q * (index + 1)) + (r * index + r) := by ring
      _ = count * (q * (index + 1)) + (count * a + b + r) := by rw [hrk]
      _ = count * (q * (index + 1) + a) + (b + r) := by ring
  have hend : committeeSliceEnd V index count = q * (index + 1) + a + (b + r) / count := by
    unfold committeeSliceEnd
    rw [hend_eq, Nat.mul_add_div hcount]
  have hcarry : (b + r) / count = if count ≤ b + r then 1 else 0 := by
    split_ifs with hge
    · have hlt : b + r - count < count := by omega
      have hsplit : b + r = count * 1 + (b + r - count) := by omega
      rw [hsplit, Nat.mul_add_div hcount, Nat.div_eq_of_lt hlt, Nat.add_zero]
    · exact Nat.div_eq_of_lt (by omega)
  unfold committeeSliceLength
  rw [hend, hstart, hcarry]
  have hq : q * (index + 1) = q * index + q := by ring
  rw [hq]
  have hsub : ∀ x y z w : ℕ, (x + y + z + w) - (x + z) = y + w := by omega
  exact hsub (q * index) q a (if count ≤ b + r then 1 else 0)

/-- Lower bound: every committee slice has size at least `V / count`. -/
theorem div_le_committeeSliceLength {V index count : ℕ} (hcount : 0 < count) :
    V / count ≤ committeeSliceLength V index count := by
  rw [committeeSliceLength_eq_div_add hcount]
  exact Nat.le_add_right _ _

/-- Upper bound: every committee slice has size at most `V / count + 1`. -/
theorem committeeSliceLength_le_div_add_one {V index count : ℕ} (hcount : 0 < count) :
    committeeSliceLength V index count ≤ V / count + 1 := by
  rw [committeeSliceLength_eq_div_add hcount]
  split_ifs <;> omega

/-- When `count ∣ V`, every committee slice has exact size `V / count`. -/
theorem committeeSliceLength_eq_div_of_dvd {V index count : ℕ} (hcount : 0 < count)
    (hdvd : count ∣ V) :
    committeeSliceLength V index count = V / count := by
  rw [committeeSliceLength_eq_div_add hcount, Nat.mod_eq_zero_of_dvd hdvd]
  simp only [zero_mul, Nat.zero_mod, add_zero]
  have hnot : ¬ count ≤ 0 := Nat.not_le_of_gt hcount
  simp [hnot]

/-- At `index = 0`, the slice size is always exactly `V / count`. -/
theorem committeeSliceLength_zero_eq_div (V count : ℕ) :
    committeeSliceLength V 0 count = V / count := by
  unfold committeeSliceLength committeeSliceStart committeeSliceEnd
  simp [Nat.zero_div]

/-- At the last slice `index = count - 1`, if `count` does not divide `V`, the slice size is
strictly larger: `V / count + 1`. -/
theorem committeeSliceLength_pred_eq_div_add_one {V count : ℕ} (hcount : 0 < count)
    (hndvd : ¬ count ∣ V) :
    committeeSliceLength V (count - 1) count = V / count + 1 := by
  have hrpos : 0 < V % count := Nat.pos_of_ne_zero (fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h))
  have hrlt : V % count < count := Nat.mod_lt V hcount
  have hlast : count - 1 + 1 = count := Nat.sub_add_cancel hcount
  unfold committeeSliceLength committeeSliceEnd committeeSliceStart
  rw [hlast, Nat.mul_div_cancel V hcount]
  set q := V / count
  set r := V % count
  have hV : V = count * q + r := (Nat.div_add_mod V count).symm
  have hnum : V * (count - 1) = count * (q * (count - 1) + (r - 1)) + (count - r) := by
    zify [hcount, hrpos, hrlt.le]
    have hVz : (V : ℤ) = (count : ℤ) * (q : ℤ) + (r : ℤ) := by exact_mod_cast hV
    rw [hVz]
    ring
  have hrem_lt : count - r < count := by omega
  have hstart : (V * (count - 1)) / count = q * (count - 1) + (r - 1) := by
    rw [hnum, Nat.mul_add_div hcount, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  rw [hstart]
  have hV2 : V = q * (count - 1) + q + r := by
    zify [hcount]
    have hVz : (V : ℤ) = (count : ℤ) * (q : ℤ) + (r : ℤ) := by exact_mod_cast hV
    rw [hVz]
    ring
  rw [hV2]
  have hsub : ∀ x y z : ℕ, 0 < z → (x + y + z) - (x + (z - 1)) = y + 1 := by omega
  exact hsub (q * (count - 1)) q r hrpos

/-- Telescoping sum: the `count` committee slices partition all `V` active validators. -/
theorem sum_committeeSliceLength {V count : ℕ} (hcount : 0 < count) :
    ∑ k ∈ Finset.range count, committeeSliceLength V k count = V := by
  have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m, committeeSliceLength V k count =
      committeeSliceStart V m count := by
    intro m
    induction m with
    | zero =>
      simp [committeeSliceStart]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      unfold committeeSliceLength committeeSliceEnd committeeSliceStart
      have hle : (V * m) / count ≤ (V * (m + 1)) / count :=
        Nat.div_le_div_right (Nat.mul_le_mul_left V (Nat.le_succ m))
      omega
  rw [htel count]
  unfold committeeSliceStart
  exact Nat.mul_div_cancel V hcount

/-- Exact count of oversized (`V / count + 1`) committee slices across an epoch: precisely
`V % count` out of `count` committees receive the extra validator. -/
theorem card_committeeSliceLength_eq_div_add_one {V count : ℕ} (hcount : 0 < count) :
    ((Finset.range count).filter
      (fun k ↦ committeeSliceLength V k count = V / count + 1)).card = V % count := by
  have hsum := sum_committeeSliceLength (V := V) hcount
  have hstep : ∀ k ∈ Finset.range count,
      committeeSliceLength V k count =
        V / count + if committeeSliceLength V k count = V / count + 1 then 1 else 0 := by
    intro k _
    have hlo := div_le_committeeSliceLength (V := V) (index := k) hcount
    have hhi := committeeSliceLength_le_div_add_one (V := V) (index := k) hcount
    split_ifs with h <;> omega
  have hrewrite :
      ∑ k ∈ Finset.range count, committeeSliceLength V k count =
        count * (V / count) +
          ((Finset.range count).filter
            (fun k ↦ committeeSliceLength V k count = V / count + 1)).card := by
    calc
      ∑ k ∈ Finset.range count, committeeSliceLength V k count
          = ∑ k ∈ Finset.range count,
              (V / count + if committeeSliceLength V k count = V / count + 1 then 1 else 0) :=
            Finset.sum_congr rfl hstep
      _ = ∑ k ∈ Finset.range count, (V / count) +
            ∑ k ∈ Finset.range count,
              (if committeeSliceLength V k count = V / count + 1 then 1 else 0) :=
            Finset.sum_add_distrib
      _ = count * (V / count) +
            ((Finset.range count).filter
              (fun k ↦ committeeSliceLength V k count = V / count + 1)).card := by
            simp [Finset.sum_ite]
  have hdivmod := Nat.div_add_mod V count
  omega

/-! ## Committee count, `compute_committee`, and `get_beacon_committee` -/

/-- Number of committees per slot (`get_committee_count_per_slot`) under `cfg` for `V` active
validators: `max 1 (min MAX_COMMITTEES_PER_SLOT (V / SLOTS_PER_EPOCH / TARGET_COMMITTEE_SIZE))`. -/
@[expose] def CommitteeConfig.committeeCountPerSlot (cfg : CommitteeConfig) (V : ℕ) : ℕ :=
  max 1 (min cfg.maxCommitteesPerSlot (V / cfg.slotsPerEpoch / cfg.targetCommitteeSize))

/-- Positivity of `committeeCountPerSlot`. -/
theorem CommitteeConfig.committeeCountPerSlot_pos (cfg : CommitteeConfig) (V : ℕ) :
    0 < cfg.committeeCountPerSlot V :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)

/-- Total committees per epoch under `cfg`: `committeeCountPerSlot V * slotsPerEpoch`. -/
@[expose] def CommitteeConfig.totalCommitteesPerEpoch (cfg : CommitteeConfig) (V : ℕ) : ℕ :=
  cfg.committeeCountPerSlot V * cfg.slotsPerEpoch

/-- Positivity of `totalCommitteesPerEpoch`. -/
theorem CommitteeConfig.totalCommitteesPerEpoch_pos (cfg : CommitteeConfig) (V : ℕ) :
    0 < cfg.totalCommitteesPerEpoch V :=
  Nat.mul_pos (cfg.committeeCountPerSlot_pos V) cfg.slotsPerEpoch_pos

/-- Mainnet `get_committee_count_per_slot` for `V` active validators. -/
@[expose] def getCommitteeCountPerSlot (V : ℕ) : ℕ :=
  mainnetCommitteeConfig.committeeCountPerSlot V

private theorem getCommitteeCountPerSlot_eq (V : ℕ) :
    getCommitteeCountPerSlot V = max 1 (min 64 (V / 32 / 128)) := rfl

/-- Positivity of `getCommitteeCountPerSlot`. -/
theorem getCommitteeCountPerSlot_pos (V : ℕ) : 0 < getCommitteeCountPerSlot V :=
  mainnetCommitteeConfig.committeeCountPerSlot_pos V

/-- Mainnet total committees per epoch (`committees_per_slot * SLOTS_PER_EPOCH`). -/
@[expose] def getTotalCommitteesPerEpoch (V : ℕ) : ℕ :=
  mainnetCommitteeConfig.totalCommitteesPerEpoch V

private theorem getTotalCommitteesPerEpoch_eq (V : ℕ) :
    getTotalCommitteesPerEpoch V = getCommitteeCountPerSlot V * 32 := rfl

/-- Positivity of `getTotalCommitteesPerEpoch`. -/
theorem getTotalCommitteesPerEpoch_pos (V : ℕ) : 0 < getTotalCommitteesPerEpoch V :=
  mainnetCommitteeConfig.totalCommitteesPerEpoch_pos V

/-- When `V ≥ 262,144 = 64 * 32 * 128`, `getCommitteeCountPerSlot V` saturates at `64`. -/
theorem getCommitteeCountPerSlot_eq_max_of_ge {V : ℕ} (hV : 262144 ≤ V) :
    getCommitteeCountPerSlot V = maxCommitteesPerSlot := by
  rw [getCommitteeCountPerSlot_eq]
  change max 1 (min 64 (V / 32 / 128)) = 64
  omega

/-- When `V ≥ 262,144`, total committees per epoch saturate at `2048 = 64 * 32`. -/
theorem getTotalCommitteesPerEpoch_eq_of_ge {V : ℕ} (hV : 262144 ≤ V) :
    getTotalCommitteesPerEpoch V = 2048 := by
  rw [getTotalCommitteesPerEpoch_eq, getCommitteeCountPerSlot_eq_max_of_ge hV]
  decide

/-- Flat epoch-wide committee index `(slot % SLOTS_PER_EPOCH) * committeesPerSlot + index`. -/
@[expose] def flatCommitteeIndex (V slot index : ℕ) : ℕ :=
  (slot % slotsPerEpoch) * getCommitteeCountPerSlot V + index

/-- Valid `(slot, index)` inputs yield a flat index strictly below
`getTotalCommitteesPerEpoch V`. -/
theorem flatCommitteeIndex_lt {V slot index : ℕ} (hidx : index < getCommitteeCountPerSlot V) :
    flatCommitteeIndex V slot index < getTotalCommitteesPerEpoch V := by
  rw [getTotalCommitteesPerEpoch_eq]
  change (slot % 32) * getCommitteeCountPerSlot V + index < getCommitteeCountPerSlot V * 32
  have hmod : slot % 32 < 32 := Nat.mod_lt slot (by decide)
  have h1 : (slot % 32 + 1) * getCommitteeCountPerSlot V ≤ 32 * getCommitteeCountPerSlot V :=
    Nat.mul_le_mul_right _ hmod
  rw [Nat.add_mul, Nat.one_mul] at h1
  have hcomm : 32 * getCommitteeCountPerSlot V = getCommitteeCountPerSlot V * 32 := Nat.mul_comm _ _
  omega

/-- Phase 0 `compute_committee`: selects the `index`-th shuffled slice of `indices` out of `count`
committees using `computeShuffledPerm`. -/
def computeCommittee {Seed : Type u} (oracle : ShuffleOracle Seed) (seed : Seed)
    (indices : List ℕ) (index count : ℕ) (hcount : 0 < count) (hidx : index < count) : List ℕ :=
  let perm := computeShuffledPerm oracle seed shuffleRoundCount indices.length
  List.ofFn fun (j : Fin (committeeSliceLength indices.length index count)) ↦
    let pos : Fin indices.length :=
      ⟨committeeSliceStart indices.length index count + j.val,
        committeeSlicePos_lt hcount hidx j.isLt⟩
    indices[(perm pos).val]'((perm pos).isLt)

/-- Length of `computeCommittee` equals `committeeSliceLength indices.length index count`. -/
@[simp]
theorem computeCommittee_length {Seed : Type u} (oracle : ShuffleOracle Seed) (seed : Seed)
    (indices : List ℕ) (index count : ℕ) (hcount : 0 < count) (hidx : index < count) :
    (computeCommittee oracle seed indices index count hcount hidx).length =
      committeeSliceLength indices.length index count := by
  unfold computeCommittee
  exact List.length_ofFn

/-- Every validator returned by `computeCommittee` belongs to `indices`. -/
theorem mem_computeCommittee_subset {Seed : Type u} (oracle : ShuffleOracle Seed) (seed : Seed)
    (indices : List ℕ) (index count : ℕ) (hcount : 0 < count) (hidx : index < count)
    {v : ℕ} (hv : v ∈ computeCommittee oracle seed indices index count hcount hidx) :
    v ∈ indices := by
  unfold computeCommittee at hv
  rw [List.mem_ofFn] at hv
  obtain ⟨j, rfl⟩ := hv
  exact List.getElem_mem _

/-- If the input active validator list has no duplicates, `computeCommittee` has no duplicates
(because `computeShuffledPerm` is a bijection). -/
theorem computeCommittee_nodup {Seed : Type u} (oracle : ShuffleOracle Seed) (seed : Seed)
    (indices : List ℕ) (index count : ℕ) (hcount : 0 < count) (hidx : index < count)
    (hnodup : indices.Nodup) :
    (computeCommittee oracle seed indices index count hcount hidx).Nodup := by
  unfold computeCommittee
  rw [List.nodup_ofFn]
  intro j₁ j₂ heq
  have hshuf : (computeShuffledPerm oracle seed shuffleRoundCount indices.length
      ⟨committeeSliceStart indices.length index count + j₁.val,
        committeeSlicePos_lt hcount hidx j₁.isLt⟩).val =
      (computeShuffledPerm oracle seed shuffleRoundCount indices.length
      ⟨committeeSliceStart indices.length index count + j₂.val,
        committeeSlicePos_lt hcount hidx j₂.isLt⟩).val :=
    (List.Nodup.getElem_inj_iff hnodup).mp heq
  have hfin : (⟨committeeSliceStart indices.length index count + j₁.val,
      committeeSlicePos_lt hcount hidx j₁.isLt⟩ : Fin indices.length) =
      ⟨committeeSliceStart indices.length index count + j₂.val,
        committeeSlicePos_lt hcount hidx j₂.isLt⟩ :=
    (computeShuffledPerm oracle seed shuffleRoundCount indices.length).injective (Fin.ext hshuf)
  have hval : committeeSliceStart indices.length index count + j₁.val =
      committeeSliceStart indices.length index count + j₂.val :=
    congrArg Fin.val hfin
  exact Fin.ext (Nat.add_left_cancel hval)

/-- Phase 0 `get_beacon_committee(state, slot, index)` (`main.tex:947`). -/
def getBeaconCommittee {Root : Type u} {Seed : Type v} (oracle : ShuffleOracle Seed)
    (seed : Seed) (state : BeaconState Root) (slot index : ℕ)
    (hidx : index < getCommitteeCountPerSlot
      (getActiveValidatorIndices state.validators (computeEpochAtSlot slot)).length) :
    List ℕ :=
  let indices := getActiveValidatorIndices state.validators (computeEpochAtSlot slot)
  computeCommittee oracle seed indices
    (flatCommitteeIndex indices.length slot index)
    (getTotalCommitteesPerEpoch indices.length)
    (getTotalCommitteesPerEpoch_pos indices.length)
    (flatCommitteeIndex_lt hidx)

/-- Exact length formula for `getBeaconCommittee`. -/
theorem getBeaconCommittee_length {Root : Type u} {Seed : Type v} (oracle : ShuffleOracle Seed)
    (seed : Seed) (state : BeaconState Root) (slot index : ℕ)
    (hidx : index < getCommitteeCountPerSlot
      (getActiveValidatorIndices state.validators (computeEpochAtSlot slot)).length) :
    (getBeaconCommittee oracle seed state slot index hidx).length =
      committeeSliceLength
        (getActiveValidatorIndices state.validators (computeEpochAtSlot slot)).length
        (flatCommitteeIndex
          (getActiveValidatorIndices state.validators (computeEpochAtSlot slot)).length
          slot index)
        (getTotalCommitteesPerEpoch
          (getActiveValidatorIndices state.validators (computeEpochAtSlot slot)).length) :=
  computeCommittee_length oracle seed _ _ _ (getTotalCommitteesPerEpoch_pos _)
    (flatCommitteeIndex_lt hidx)

/-- Every validator returned by `getBeaconCommittee` is active at `computeEpochAtSlot slot`. -/
theorem mem_getBeaconCommittee_active {Root : Type u} {Seed : Type v}
    (oracle : ShuffleOracle Seed) (seed : Seed) (state : BeaconState Root) (slot index : ℕ)
    (hidx : index < getCommitteeCountPerSlot
      (getActiveValidatorIndices state.validators (computeEpochAtSlot slot)).length)
    {v : ℕ} (hv : v ∈ getBeaconCommittee oracle seed state slot index hidx) :
    v ∈ getActiveValidatorIndices state.validators (computeEpochAtSlot slot) :=
  mem_computeCommittee_subset oracle seed _ _ _ (getTotalCommitteesPerEpoch_pos _)
    (flatCommitteeIndex_lt hidx) hv

/-- `getBeaconCommittee` produces a duplicate-free list of validator indices. -/
theorem getBeaconCommittee_nodup {Root : Type u} {Seed : Type v} (oracle : ShuffleOracle Seed)
    (seed : Seed) (state : BeaconState Root) (slot index : ℕ)
    (hidx : index < getCommitteeCountPerSlot
      (getActiveValidatorIndices state.validators (computeEpochAtSlot slot)).length) :
    (getBeaconCommittee oracle seed state slot index hidx).Nodup :=
  computeCommittee_nodup oracle seed _ _ _ (getTotalCommitteesPerEpoch_pos _)
    (flatCommitteeIndex_lt hidx) (getActiveValidatorIndices_nodup _ _)

/-! ## Section 4.1 Three-Regime Active Validator Bounds (`main.tex:954-969`) -/

/-- Arithmetic core of Regime 1 (`V ≤ 4,194,304`, `main.tex:957-960`): for every active validator
count `V ≤ 4,194,304` and every valid `(slot, index)`, the mainnet committee size is at most
`MAX1 = 2048`. -/
theorem mainnet_committeeSliceLength_le_max_of_le {V slot index : ℕ}
    (hV : V ≤ activeValidatorSafeUpperBound) :
    committeeSliceLength V (flatCommitteeIndex V slot index) (getTotalCommitteesPerEpoch V) ≤
      maxValidatorsPerCommittee := by
  have hcount_pos : 0 < getTotalCommitteesPerEpoch V := getTotalCommitteesPerEpoch_pos V
  by_cases hsat : 262144 ≤ V
  · have htot : getTotalCommitteesPerEpoch V = 2048 := getTotalCommitteesPerEpoch_eq_of_ge hsat
    rw [htot]
    by_cases htop : V = 4194304
    · subst htop
      have hdvd : (2048 : ℕ) ∣ 4194304 := by decide
      rw [committeeSliceLength_eq_div_of_dvd (by decide) hdvd]
      decide
    · have hlt : V < 4194304 := by
        change V ≤ 4194304 at hV
        omega
      have hle := committeeSliceLength_le_div_add_one (V := V)
        (index := flatCommitteeIndex V slot index) (count := 2048) (by decide)
      change committeeSliceLength V (flatCommitteeIndex V slot index) 2048 ≤ 2048
      omega
  · have hle := committeeSliceLength_le_div_add_one (V := V)
      (index := flatCommitteeIndex V slot index)
      (count := getTotalCommitteesPerEpoch V) hcount_pos
    have hdiv_le : V / getTotalCommitteesPerEpoch V ≤ 256 := by
      rw [getTotalCommitteesPerEpoch_eq, getCommitteeCountPerSlot_eq]
      by_cases hsmall : V < 4096
      · have hc : max 1 (min 64 (V / 32 / 128)) = 1 := by omega
        rw [hc]
        omega
      · have hq : 1 ≤ V / 32 / 128 := by omega
        have hqlt : V / 32 / 128 < 64 := by omega
        have hc : max 1 (min 64 (V / 32 / 128)) = V / 32 / 128 := by omega
        rw [hc]
        set q := V / 32 / 128
        have hqpos : 0 < q * 32 := by omega
        have hVlt : V < (q + 1) * 4096 := by omega
        have hbound : V < 256 * (q * 32) := by omega
        exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hqpos).mpr hbound)
    change committeeSliceLength V (flatCommitteeIndex V slot index)
      (getTotalCommitteesPerEpoch V) ≤ 2048
    omega

/-- **Section 4.1, Regime 1 (`main.tex:957-960`)**: when the number of active validators `V` at
`computeEpochAtSlot slot` satisfies `V ≤ 4,194,304`, `|get_beacon_committee(state, slot, index)| ≤
MAX1` (`2048`) holds for all valid `(slot, index)`. -/
theorem committeeLength_le_max_of_le {Root : Type u} {Seed : Type v}
    (oracle : ShuffleOracle Seed) (seed : Seed) (state : BeaconState Root) (slot index : ℕ)
    (hidx : index < getCommitteeCountPerSlot
      (getActiveValidatorIndices state.validators (computeEpochAtSlot slot)).length)
    (hV : (getActiveValidatorIndices state.validators (computeEpochAtSlot slot)).length ≤
      activeValidatorSafeUpperBound) :
    (getBeaconCommittee oracle seed state slot index hidx).length ≤ maxValidatorsPerCommittee := by
  rw [getBeaconCommittee_length]
  exact mainnet_committeeSliceLength_le_max_of_le hV

/-- Arithmetic core of Regime 2 (`4,194,304 < V < 4,196,352`, `main.tex:961-962`): within any
`epoch`, `(slot = epoch * 32 + 31, index = 63)` produces a committee of size `2049 > MAX1`. -/
theorem exists_mainnet_committeeSliceLength_gt_max_of_between {V : ℕ} (epoch : ℕ)
    (hlo : activeValidatorSafeUpperBound < V)
    (hhi : V < activeValidatorAlwaysOOBLowerBound) :
    ∃ (slot index : ℕ), computeEpochAtSlot slot = epoch ∧
      index < getCommitteeCountPerSlot V ∧
      maxValidatorsPerCommittee <
        committeeSliceLength V (flatCommitteeIndex V slot index)
          (getTotalCommitteesPerEpoch V) := by
  change 4194304 < V at hlo
  change V < 4196352 at hhi
  have hsat : 262144 ≤ V := by omega
  have hc : getCommitteeCountPerSlot V = 64 := getCommitteeCountPerSlot_eq_max_of_ge hsat
  have htot : getTotalCommitteesPerEpoch V = 2048 := getTotalCommitteesPerEpoch_eq_of_ge hsat
  refine ⟨epoch * slotsPerEpoch + 31, 63, ?_, ?_, ?_⟩
  · exact computeEpochAtSlot_mul_add (by decide)
  · rw [hc]
    decide
  · rw [htot]
    have hflat : flatCommitteeIndex V (epoch * slotsPerEpoch + 31) 63 = 2047 := by
      unfold flatCommitteeIndex
      rw [hc, mul_slotsPerEpoch_add_mod (by decide)]
    rw [hflat]
    have hndvd : ¬ (2048 : ℕ) ∣ V := by
      intro ⟨k, hk⟩
      omega
    have hlen := committeeSliceLength_pred_eq_div_add_one (V := V) (count := 2048) (by decide) hndvd
    change 2048 < committeeSliceLength V (2048 - 1) 2048
    rw [hlen]
    omega

/-- Complementary sharpness for Regime 2 (`4,194,304 < V < 4,196,352`): within any `epoch`,
`(slot = epoch * 32, index = 0)` still has committee size `2048 ≤ MAX1`, showing that Regime 2 is
strictly partial (neither safe nor universally out-of-bounds). -/
theorem exists_mainnet_committeeSliceLength_le_max_of_between {V : ℕ} (epoch : ℕ)
    (hlo : activeValidatorSafeUpperBound < V)
    (hhi : V < activeValidatorAlwaysOOBLowerBound) :
    ∃ (slot index : ℕ), computeEpochAtSlot slot = epoch ∧
      index < getCommitteeCountPerSlot V ∧
      committeeSliceLength V (flatCommitteeIndex V slot index)
        (getTotalCommitteesPerEpoch V) ≤ maxValidatorsPerCommittee := by
  change 4194304 < V at hlo
  change V < 4196352 at hhi
  have hsat : 262144 ≤ V := by omega
  have hc : getCommitteeCountPerSlot V = 64 := getCommitteeCountPerSlot_eq_max_of_ge hsat
  have htot : getTotalCommitteesPerEpoch V = 2048 := getTotalCommitteesPerEpoch_eq_of_ge hsat
  refine ⟨epoch * slotsPerEpoch, 0, ?_, ?_, ?_⟩
  · simpa using computeEpochAtSlot_mul_add (epoch := epoch) (offset := 0) (by decide)
  · rw [hc]
    decide
  · rw [htot]
    have hflat : flatCommitteeIndex V (epoch * slotsPerEpoch) 0 = 0 := by
      unfold flatCommitteeIndex
      have hmod : (epoch * slotsPerEpoch) % slotsPerEpoch = 0 := by simp
      rw [hmod]
      simp
    rw [hflat, committeeSliceLength_zero_eq_div]
    change V / 2048 ≤ 2048
    omega

/-- **Section 4.1, Regime 2 (`main.tex:961-962`)**: when the number of active validators at `epoch`
satisfies `4,194,304 < V < 4,196,352`, there exists a valid `(slot, index)` in `epoch` such that
`|get_beacon_committee(state, slot, index)| > MAX1`. -/
theorem exists_committeeLength_gt_max_of_between {Root : Type u} {Seed : Type v}
    (oracle : ShuffleOracle Seed) (seed : Seed) (state : BeaconState Root) (epoch : ℕ)
    (hlo : activeValidatorSafeUpperBound <
      (getActiveValidatorIndices state.validators epoch).length)
    (hhi : (getActiveValidatorIndices state.validators epoch).length <
      activeValidatorAlwaysOOBLowerBound) :
    ∃ (slot index : ℕ)
      (hidx : index < getCommitteeCountPerSlot
        (getActiveValidatorIndices state.validators (computeEpochAtSlot slot)).length),
      computeEpochAtSlot slot = epoch ∧
      maxValidatorsPerCommittee <
        (getBeaconCommittee oracle seed state slot index hidx).length := by
  obtain ⟨slot, index, hepoch, hidx0, hgt⟩ :=
    exists_mainnet_committeeSliceLength_gt_max_of_between epoch hlo hhi
  have hidx : index < getCommitteeCountPerSlot
      (getActiveValidatorIndices state.validators (computeEpochAtSlot slot)).length := by
    simpa [hepoch] using hidx0
  refine ⟨slot, index, hidx, hepoch, ?_⟩
  rw [getBeaconCommittee_length]
  simpa [hepoch] using hgt

/-- Exact counting refinement for Regime 2: for `4,194,304 < V < 4,196,352`, exactly
`V - 4,194,304` out of the `2048` flat committee indices in an epoch exceed `MAX1 = 2048`. -/
theorem card_oversized_committees_of_between {V : ℕ}
    (hlo : activeValidatorSafeUpperBound < V)
    (hhi : V < activeValidatorAlwaysOOBLowerBound) :
    ((Finset.range 2048).filter
      (fun k ↦ maxValidatorsPerCommittee < committeeSliceLength V k 2048)).card =
      V - activeValidatorSafeUpperBound := by
  change 4194304 < V at hlo
  change V < 4196352 at hhi
  have hdiv : V / 2048 = 2048 := by omega
  have hmod : V % 2048 = V - 4194304 := by omega
  have heq : ((Finset.range 2048).filter
      (fun k ↦ maxValidatorsPerCommittee < committeeSliceLength V k 2048)) =
      ((Finset.range 2048).filter
        (fun k ↦ committeeSliceLength V k 2048 = V / 2048 + 1)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun _ ↦ ?_
    have hlo' := div_le_committeeSliceLength (V := V) (index := k) (count := 2048) (by decide)
    have hhi' := committeeSliceLength_le_div_add_one (V := V) (index := k) (count := 2048)
      (by decide)
    change (2048 < committeeSliceLength V k 2048) ↔
      (committeeSliceLength V k 2048 = V / 2048 + 1)
    omega
  rw [heq, card_committeeSliceLength_eq_div_add_one (by decide), hmod]
  rfl

/-- Arithmetic core of Regime 3 (`4,196,352 ≤ V`, `main.tex:963-965`): for every valid
`(slot, index)`, the committee size strictly exceeds `MAX1 = 2048`. -/
theorem mainnet_committeeSliceLength_gt_max_of_ge {V slot index : ℕ}
    (hV : activeValidatorAlwaysOOBLowerBound ≤ V) :
    maxValidatorsPerCommittee <
      committeeSliceLength V (flatCommitteeIndex V slot index) (getTotalCommitteesPerEpoch V) := by
  change 4196352 ≤ V at hV
  have hsat : 262144 ≤ V := by omega
  rw [getTotalCommitteesPerEpoch_eq_of_ge hsat]
  have hlo := div_le_committeeSliceLength (V := V)
    (index := flatCommitteeIndex V slot index) (count := 2048) (by decide)
  change 2048 < committeeSliceLength V (flatCommitteeIndex V slot index) 2048
  omega

/-- **Section 4.1, Regime 3 (`main.tex:963-965`)**: when the number of active validators at
`computeEpochAtSlot slot` satisfies `4,196,352 ≤ V`, `|get_beacon_committee(state, slot, index)| >
MAX1` holds for every valid `(slot, index)`. -/
theorem committeeLength_gt_max_of_ge {Root : Type u} {Seed : Type v}
    (oracle : ShuffleOracle Seed) (seed : Seed) (state : BeaconState Root) (slot index : ℕ)
    (hidx : index < getCommitteeCountPerSlot
      (getActiveValidatorIndices state.validators (computeEpochAtSlot slot)).length)
    (hV : activeValidatorAlwaysOOBLowerBound ≤
      (getActiveValidatorIndices state.validators (computeEpochAtSlot slot)).length) :
    maxValidatorsPerCommittee < (getBeaconCommittee oracle seed state slot index hidx).length := by
  rw [getBeaconCommittee_length]
  exact mainnet_committeeSliceLength_gt_max_of_ge hV

/-- Lower non-emptiness bound: when `V ≥ SLOTS_PER_EPOCH = 32`, every committee is nonempty. -/
theorem mainnet_committeeSliceLength_pos_of_ge_slotsPerEpoch {V slot index : ℕ}
    (hV : slotsPerEpoch ≤ V) :
    1 ≤ committeeSliceLength V (flatCommitteeIndex V slot index)
      (getTotalCommitteesPerEpoch V) := by
  change 32 ≤ V at hV
  have hlo := div_le_committeeSliceLength (V := V)
    (index := flatCommitteeIndex V slot index)
    (count := getTotalCommitteesPerEpoch V) (getTotalCommitteesPerEpoch_pos V)
  have hdiv : 1 ≤ V / getTotalCommitteesPerEpoch V := by
    rw [getTotalCommitteesPerEpoch_eq, getCommitteeCountPerSlot_eq]
    by_cases hsmall : V < 4096
    · have hc : max 1 (min 64 (V / 32 / 128)) = 1 := by omega
      rw [hc]
      omega
    · by_cases hmid : V < 262144
      · have hc : max 1 (min 64 (V / 32 / 128)) = V / 32 / 128 := by omega
        rw [hc]
        set q := V / 32 / 128
        have hqpos : 0 < q * 32 := by omega
        have hle : 1 * (q * 32) ≤ V := by omega
        exact (Nat.le_div_iff_mul_le hqpos).mpr hle
      · have hc : max 1 (min 64 (V / 32 / 128)) = 64 := by omega
        rw [hc]
        omega
  exact Nat.le_trans hdiv hlo

/-! ## Checked `get_attesting_indices` (Listing `algo-get_att`, `main.tex:937-951`) -/

/-- Recursive helper implementing `set(index for i, index in enumerate(committee) if bits[i])`
with explicit bounds checking matching Python `IndexError` / `[S1]`. -/
def collectAttestingIndicesLoop (committee : List ℕ) (bits : List Bool) (i : ℕ)
    (acc : Finset ℕ) : Except TransitionError (Finset ℕ) :=
  match committee with
  | [] => .ok acc
  | v :: rest =>
      match bits[i]? with
      | none => .error .outOfBounds
      | some true => collectAttestingIndicesLoop rest bits (i + 1) (insert v acc)
      | some false => collectAttestingIndicesLoop rest bits (i + 1) acc

/-- Checked reference implementation of `get_attesting_indices` (Listing `algo-get_att`,
`main.tex:937-951`): returns `.error .outOfBounds` if `bits[i]` is accessed out of bounds, and
`.ok S` otherwise. -/
def getAttestingIndicesChecked (committee : List ℕ) (bits : List Bool) :
    Except TransitionError (Finset ℕ) :=
  collectAttestingIndicesLoop committee bits 0 ∅

private theorem collectAttestingIndicesLoop_error_of_gt {committee : List ℕ} {bits : List Bool}
    {i : ℕ} {acc : Finset ℕ} (hi_le : i ≤ bits.length)
    (hgt : bits.length < i + committee.length) :
    collectAttestingIndicesLoop committee bits i acc = .error .outOfBounds := by
  induction committee generalizing i acc with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hgt
    omega
  | cons v rest ih =>
    unfold collectAttestingIndicesLoop
    by_cases hi : i < bits.length
    · rw [List.getElem?_eq_getElem hi]
      have hnext_le : i + 1 ≤ bits.length := hi
      have hnext_gt : bits.length < (i + 1) + rest.length := by
        simp only [List.length_cons] at hgt; omega
      cases bits[i]
      · exact ih hnext_le hnext_gt
      · exact ih hnext_le hnext_gt
    · have hnone : bits[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hi)
      rw [hnone]

private theorem collectAttestingIndicesLoop_ok_of_le {committee : List ℕ} {bits : List Bool}
    {i : ℕ} {acc : Finset ℕ} (hle : i + committee.length ≤ bits.length) :
    ∃ S : Finset ℕ, collectAttestingIndicesLoop committee bits i acc = .ok S ∧
      ∀ v, v ∈ S ↔ v ∈ acc ∨
        ∃ (k : ℕ) (hk : k < committee.length) (hbk : i + k < bits.length),
          committee[k] = v ∧ bits[i + k] = true := by
  induction committee generalizing i acc with
  | nil =>
    refine ⟨acc, rfl, fun v ↦ ?_⟩
    simp
  | cons v rest ih =>
    have hi : i < bits.length := by simp only [List.length_cons] at hle; omega
    have hrest : (i + 1) + rest.length ≤ bits.length := by
      simp only [List.length_cons] at hle; omega
    unfold collectAttestingIndicesLoop
    rw [List.getElem?_eq_getElem hi]
    cases hbit : bits[i]
    · obtain ⟨S, hok, hmem⟩ := ih hrest
      refine ⟨S, hok, fun w ↦ ?_⟩
      rw [hmem]
      constructor
      · rintro (ha | ⟨k, hk, hbk, hget, hb⟩)
        · exact Or.inl ha
        · refine Or.inr ⟨k + 1, by simp [hk], by omega, by simpa using hget, ?_⟩
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using hb
      · rintro (ha | ⟨k, hk, hbk, hget, hb⟩)
        · exact Or.inl ha
        · cases k with
          | zero =>
            simp only [Nat.add_zero] at hb
            rw [hbit] at hb
            contradiction
          | succ k' =>
            refine Or.inr ⟨k', by simpa using hk, by omega, by simpa using hget, ?_⟩
            simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hb
    · obtain ⟨S, hok, hmem⟩ := ih (acc := insert v acc) hrest
      refine ⟨S, hok, fun w ↦ ?_⟩
      rw [hmem, Finset.mem_insert]
      constructor
      · rintro ((rfl | ha) | ⟨k, hk, hbk, hget, hb⟩)
        · exact Or.inr ⟨0, by simp, by simpa using hi, rfl, by simpa using hbit⟩
        · exact Or.inl ha
        · refine Or.inr ⟨k + 1, by simp [hk], by omega, by simpa using hget, ?_⟩
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using hb
      · rintro (ha | ⟨k, hk, hbk, hget, hb⟩)
        · exact Or.inl (Or.inr ha)
        · cases k with
          | zero =>
            simp only [List.getElem_cons_zero] at hget
            exact Or.inl (Or.inl hget.symm)
          | succ k' =>
            refine Or.inr ⟨k', by simpa using hk, by omega, by simpa using hget, ?_⟩
            simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hb

/-- `getAttestingIndicesChecked` returns `.error .outOfBounds` whenever `bits.length <
committee.length`. -/
theorem getAttestingIndicesChecked_error_of_gt {committee : List ℕ} {bits : List Bool}
    (hgt : bits.length < committee.length) :
    getAttestingIndicesChecked committee bits = .error .outOfBounds :=
  collectAttestingIndicesLoop_error_of_gt (Nat.zero_le _) (by simpa using hgt)

/-- When `committee.length ≤ bits.length`, `getAttestingIndicesChecked` succeeds with `.ok S`
containing exactly the committee members whose corresponding bit is `true`. -/
theorem getAttestingIndicesChecked_ok_of_le {committee : List ℕ} {bits : List Bool}
    (hle : committee.length ≤ bits.length) :
    ∃ S : Finset ℕ, getAttestingIndicesChecked committee bits = .ok S ∧
      ∀ v, v ∈ S ↔ ∃ (k : ℕ) (hk : k < committee.length) (hbk : k < bits.length),
        committee[k] = v ∧ bits[k] = true := by
  obtain ⟨S, hok, hmem⟩ := collectAttestingIndicesLoop_ok_of_le (committee := committee)
    (bits := bits) (i := 0) (acc := ∅) (by simpa using hle)
  refine ⟨S, hok, fun v ↦ ?_⟩
  simpa using hmem v

/-- **End-to-end Regime 1 (`main.tex:926-960`)**: for `V ≤ 4,194,304` and `bits` of length
`MAX1 = 2048`, `get_attesting_indices` never triggers an array-out-of-bounds error for any valid
`(slot, index)` and returns only active validator indices. -/
theorem getAttestingIndices_no_oob_of_le {Root : Type u} {Seed : Type v}
    (oracle : ShuffleOracle Seed) (seed : Seed) (state : BeaconState Root)
    (data : AttestationData Root) (bits : List Bool)
    (hbits : bits.length = maxValidatorsPerCommittee)
    (hidx : data.index < getCommitteeCountPerSlot
      (getActiveValidatorIndices state.validators (computeEpochAtSlot data.slot)).length)
    (hV : (getActiveValidatorIndices state.validators (computeEpochAtSlot data.slot)).length ≤
      activeValidatorSafeUpperBound) :
    ∃ S : Finset ℕ,
      getAttestingIndicesChecked (getBeaconCommittee oracle seed state data.slot data.index hidx)
        bits = .ok S ∧
      ∀ v ∈ S, v ∈ getActiveValidatorIndices state.validators (computeEpochAtSlot data.slot) := by
  have hle : (getBeaconCommittee oracle seed state data.slot data.index hidx).length ≤
      bits.length := by
    rw [hbits]
    exact committeeLength_le_max_of_le oracle seed state data.slot data.index hidx hV
  obtain ⟨S, hok, hmem⟩ := getAttestingIndicesChecked_ok_of_le hle
  refine ⟨S, hok, fun v hv ↦ ?_⟩
  obtain ⟨k, hk, _, hget, _⟩ := (hmem v).mp hv
  have hvmem : v ∈ getBeaconCommittee oracle seed state data.slot data.index hidx := by
    rw [← hget]
    exact List.getElem_mem hk
  exact mem_getBeaconCommittee_active oracle seed state data.slot data.index hidx hvmem

/-- **End-to-end Regime 2 (`main.tex:961-962`)**: for `4,194,304 < V < 4,196,352` and any
`Bitlist[MAX1]` (`bits.length ≤ 2048`), there exists a valid `(slot, index)` triggering an
array-out-of-bounds error in `get_attesting_indices`. -/
theorem getAttestingIndices_exists_oob_of_between {Root : Type u} {Seed : Type v}
    (oracle : ShuffleOracle Seed) (seed : Seed) (state : BeaconState Root) (epoch : ℕ)
    (bits : List Bool) (hbits : bits.length ≤ maxValidatorsPerCommittee)
    (hlo : activeValidatorSafeUpperBound <
      (getActiveValidatorIndices state.validators epoch).length)
    (hhi : (getActiveValidatorIndices state.validators epoch).length <
      activeValidatorAlwaysOOBLowerBound) :
    ∃ (slot index : ℕ)
      (hidx : index < getCommitteeCountPerSlot
        (getActiveValidatorIndices state.validators (computeEpochAtSlot slot)).length),
      computeEpochAtSlot slot = epoch ∧
      getAttestingIndicesChecked (getBeaconCommittee oracle seed state slot index hidx) bits =
        .error .outOfBounds := by
  obtain ⟨slot, index, hidx, hepoch, hgt⟩ :=
    exists_committeeLength_gt_max_of_between oracle seed state epoch hlo hhi
  refine ⟨slot, index, hidx, hepoch, ?_⟩
  exact getAttestingIndicesChecked_error_of_gt (Nat.lt_of_le_of_lt hbits hgt)

/-- **End-to-end Regime 3 (`main.tex:963-965`)**: for `4,196,352 ≤ V` and any `Bitlist[MAX1]`
(`bits.length ≤ 2048`), every valid `(slot, index)` triggers an array-out-of-bounds error in
`get_attesting_indices`. -/
theorem getAttestingIndices_always_oob_of_ge {Root : Type u} {Seed : Type v}
    (oracle : ShuffleOracle Seed) (seed : Seed) (state : BeaconState Root)
    (data : AttestationData Root) (bits : List Bool)
    (hbits : bits.length ≤ maxValidatorsPerCommittee)
    (hidx : data.index < getCommitteeCountPerSlot
      (getActiveValidatorIndices state.validators (computeEpochAtSlot data.slot)).length)
    (hV : activeValidatorAlwaysOOBLowerBound ≤
      (getActiveValidatorIndices state.validators (computeEpochAtSlot data.slot)).length) :
    getAttestingIndicesChecked (getBeaconCommittee oracle seed state data.slot data.index hidx)
      bits = .error .outOfBounds :=
  getAttestingIndicesChecked_error_of_gt
    (Nat.lt_of_le_of_lt hbits (committeeLength_gt_max_of_ge oracle seed state data.slot
      data.index hidx hV))

end Papers.arxiv_2110_12909
