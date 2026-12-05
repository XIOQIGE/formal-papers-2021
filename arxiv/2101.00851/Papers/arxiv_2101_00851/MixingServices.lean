module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jefferson E. Simoes, Eduardo Ferreira,
   Daniel S. Menasche, Carlos A. V. Campos, "Blockchain Privacy Through Merge Avoidance and
   Mixing Services: a Hardness and an Impossibility Result", arXiv:2101.00851,
   https://arxiv.org/abs/2101.00851. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixing Services and Impossibility of Joint Incentive Compatibility

Formalization of Section 3 (Definitions 3.1–3.2, Theorem 3.1 , and the
constraint-relaxation discussion) of Simoes, Ferreira, Menasche, and Campos, *"Blockchain Privacy
Through Merge Avoidance and Mixing Services: a Hardness and an Impossibility Result"*
(`arXiv:2101.00851`, `main.tex:634-738`).

## Main definitions

* `Papers.arxiv_2101_00851.ConcealmentRoute`: a concealment route
  `R = (r₀, r₁, ..., r_n)` with applicant node `r₀` and `n` concealer nodes (`main.tex:662-668`).
* `Papers.arxiv_2101_00851.RewardScheme`: total cost `C` paid by the applicant and per-concealer
  rewards `Rᵢ` (`main.tex:667`).
* `Papers.arxiv_2101_00851.RewardScheme.IsZeroSum`,
  `Papers.arxiv_2101_00851.RewardScheme.IsLengthDependent`,
  `Papers.arxiv_2101_00851.RewardScheme.IsUniform`: the three guidelines of Theorem 3.1
  (`main.tex:689-691`, ).
* `Papers.arxiv_2101_00851.concealerBogusRoute`,
  `Papers.arxiv_2101_00851.applicantBogusRoute`,
  `Papers.arxiv_2101_00851.concealerAttackReward`,
  `Papers.arxiv_2101_00851.applicantAttackCost`: edge insertion attacks (`main.tex:670-672`,
  `702-708`).
* `Papers.arxiv_2101_00851.RewardScheme.PreventsConcealerAttack`,
  `Papers.arxiv_2101_00851.RewardScheme.PreventsApplicantAttack`: incentive compatibility
  against concealer and applicant edge insertion attacks (`main.tex:710-714`).

## Main results

* `Papers.arxiv_2101_00851.concealerAttackReward_eq` and
  `Papers.arxiv_2101_00851.applicantAttackCost_eq`: closed-form net payoffs
  `CR(l, k) = (k + 1) * R(l + k)` and `AC(l, k) = l * R(l + k)` (`main.tex:704`, `708`).
* `Papers.arxiv_2101_00851.mixing_impossibility`: **Theorem 3.1** (`main.tex:686-695`,
  ), under Zero-sum, Length-dependency, Uniformity, and nontriviality
  (`∃ R, 0 < R.length ∧ 0 < S.cost R`), no reward scheme simultaneously prevents concealer and
  applicant edge insertion attacks.
* `Papers.arxiv_2101_00851.preventsBoth_imp_nonpos` and
  `Papers.arxiv_2101_00851.preventsBoth_iff_zero_of_nonneg`: sharp characterization showing
  that among nonnegative schemes, only the identically zero scheme satisfies both inequalities.
* `Papers.arxiv_2101_00851.mixing_impossibility_fresh_sybils`: impossibility holds even when
  attackers are restricted to fresh, pairwise-distinct Sybil nodes disjoint from the original route.
* `Papers.arxiv_2101_00851.zeroRewardScheme_preventsBoth`: witness for the formalization note
  on Theorem 3.1 (`main.tex:686-716`), showing that positive reward is required under non-strict
  prevention inequalities.
* `Papers.arxiv_2101_00851.relaxZeroSumScheme_preventsBoth` and
  `Papers.arxiv_2101_00851.lastConcealerScheme_preventsBoth`: sharpness witnesses showing that
  relaxing either Zero-sum (`main.tex:724`) or Uniformity restores joint attack prevention with
  strictly positive rewards.
-/

public section

namespace Papers.arxiv_2101_00851

universe u

/-- A concealment route `R = (r₀, r₁, ..., r_n)` in an identity concealment process
(`main.tex:662-668`, Definition 3.1). -/
@[ext]
structure ConcealmentRoute (Node : Type u) where
  /-- The applicant node `r₀` requesting identity concealment. -/
  applicant : Node
  /-- The sequence `(r₁, ..., r_n)` of concealer nodes. -/
  concealers : List Node

namespace ConcealmentRoute

variable {Node : Type u}

/-- The length `n` of a concealment route: the number of concealer nodes (`main.tex:666`). -/
@[expose]
def length (R : ConcealmentRoute Node) : ℕ :=
  R.concealers.length

/-- All nodes `(r₀, r₁, ..., r_n)` appearing on the concealment route. -/
def allNodes (R : ConcealmentRoute Node) : List Node :=
  R.applicant :: R.concealers

end ConcealmentRoute

/-- A reward scheme for an identity concealment process (`main.tex:667`, Definition 3.1): assigns
a total cost `cost R` paid by the applicant node and a reward `reward R i` received by the
`i`-th concealer node. -/
@[ext]
structure RewardScheme (Node : Type u) where
  /-- Total cost `C` paid by the applicant node. -/
  cost : ConcealmentRoute Node → ℝ
  /-- Reward `Rᵢ` paid to the `i`-th concealer node (`0 ≤ i < R.length`). -/
  reward : (R : ConcealmentRoute Node) → Fin R.length → ℝ

namespace RewardScheme

variable {Node : Type u}

/-- **Zero-sum** guideline (`main.tex:689`, ): the applicant node is charged
for exactly the total reward paid to concealing nodes. -/
def IsZeroSum (S : RewardScheme Node) : Prop :=
  ∀ R : ConcealmentRoute Node, S.cost R = ∑ i : Fin R.length, S.reward R i

/-- **Length-dependency** guideline (`main.tex:690`): the cost charged to the applicant node
depends exclusively on the length of the concealment route. -/
def IsLengthDependent (S : RewardScheme Node) : Prop :=
  ∀ R₁ R₂ : ConcealmentRoute Node, R₁.length = R₂.length → S.cost R₁ = S.cost R₂

/-- **Uniformity** guideline (`main.tex:691`): all concealing nodes on a route receive equal
rewards. -/
def IsUniform (S : RewardScheme Node) : Prop :=
  ∀ (R : ConcealmentRoute Node) (i j : Fin R.length), S.reward R i = S.reward R j

/-- Under Zero-sum and Uniformity, each concealer on a route of length `l > 0` receives reward
`C / l` (`main.tex:700`). -/
theorem reward_eq_cost_div_length {S : RewardScheme Node}
    (hzs : S.IsZeroSum) (hunif : S.IsUniform)
    (R : ConcealmentRoute Node) (i : Fin R.length) :
    S.reward R i = S.cost R / (R.length : ℝ) := by
  have hsum : S.cost R = (R.length : ℝ) * S.reward R i := by
    rw [hzs R]
    have heq : ∀ j : Fin R.length, S.reward R j = S.reward R i := fun j ↦ hunif R j i
    simp [heq]
  have hlen : (R.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt i.pos)
  rw [hsum, mul_div_cancel_left₀ _ hlen]

/-- Under Zero-sum, Length-dependency, and Uniformity, individual concealer rewards depend
exclusively on the route length (`main.tex:700`). -/
theorem reward_eq_of_length_eq {S : RewardScheme Node}
    (hzs : S.IsZeroSum) (hld : S.IsLengthDependent) (hunif : S.IsUniform)
    {R₁ R₂ : ConcealmentRoute Node} (hlen : R₁.length = R₂.length)
    (i₁ : Fin R₁.length) (i₂ : Fin R₂.length) :
    S.reward R₁ i₁ = S.reward R₂ i₂ := by
  rw [reward_eq_cost_div_length hzs hunif R₁ i₁,
    reward_eq_cost_div_length hzs hunif R₂ i₂, hld R₁ R₂ hlen, hlen]

end RewardScheme

/-! ### Edge Insertion Attacks (Definition 3.2, `main.tex:670-672`, `702-714`) -/

variable {Node : Type u}

/-- Bogus concealment route produced when concealer node `pos` inserts Sybil nodes `sybils`
immediately before itself (`main.tex:670-672`, Definition 3.2). -/
def concealerBogusRoute (R : ConcealmentRoute Node) (pos : Fin R.length)
    (sybils : List Node) : ConcealmentRoute Node :=
  ⟨R.applicant, R.concealers.take pos.val ++ sybils ++ R.concealers.drop pos.val⟩

/-- The bogus route from a concealer attack has length `R.length + sybils.length`. -/
@[simp]
theorem concealerBogusRoute_length (R : ConcealmentRoute Node) (pos : Fin R.length)
    (sybils : List Node) :
    (concealerBogusRoute R pos sybils).length = R.length + sybils.length := by
  unfold concealerBogusRoute ConcealmentRoute.length
  simp only [List.length_append, List.length_take, List.length_drop]
  have hlt : pos.val < R.concealers.length := pos.isLt
  omega

/-- Bogus concealment route produced when the applicant node `r₀` inserts Sybil nodes `sybils`
into the concealment route (`main.tex:670-672`, `706-708`). -/
def applicantBogusRoute (R : ConcealmentRoute Node) (sybils : List Node) :
    ConcealmentRoute Node :=
  ⟨R.applicant, sybils ++ R.concealers⟩

/-- The bogus route from an applicant attack has length `R.length + sybils.length`. -/
@[simp]
theorem applicantBogusRoute_length (R : ConcealmentRoute Node) (sybils : List Node) :
    (applicantBogusRoute R sybils).length = R.length + sybils.length := by
  unfold applicantBogusRoute ConcealmentRoute.length
  simp [Nat.add_comm]

/-- Net reward `CR` acquired by attacking concealer `pos` when inserting `sybils`: it collects
the rewards directed to all `sybils` and to itself (`main.tex:672`, `702-704`). -/
def concealerAttackReward (S : RewardScheme Node) (R : ConcealmentRoute Node)
    (pos : Fin R.length) (sybils : List Node) : ℝ :=
  let R' := concealerBogusRoute R pos sybils
  ∑ m ∈ (Finset.univ : Finset (Fin R'.length)).filter
      (fun m ↦ pos.val ≤ m.val ∧ m.val ≤ pos.val + sybils.length),
    S.reward R' m

/-- Net cost `AC` paid by the attacking applicant node when inserting `sybils`: it is charged
the bogus-route cost `C(R')` and cashes back the rewards of all forged Sybil nodes
(`main.tex:706-708`). -/
def applicantAttackCost (S : RewardScheme Node) (R : ConcealmentRoute Node)
    (sybils : List Node) : ℝ :=
  let R' := applicantBogusRoute R sybils
  S.cost R' -
    ∑ m ∈ (Finset.univ : Finset (Fin R'.length)).filter (fun m ↦ m.val < sybils.length),
      S.reward R' m

/-- With no Sybil nodes (`sybils = []`), the concealer net reward equals its honest reward
(`main.tex:703`, `CR(l, 0) = R(l)`). -/
@[simp]
theorem concealerAttackReward_nil (S : RewardScheme Node) (R : ConcealmentRoute Node)
    (pos : Fin R.length) :
    concealerAttackReward S R pos [] = S.reward R pos := by
  have hroute : concealerBogusRoute R pos [] = R := by
    unfold concealerBogusRoute
    ext <;> simp
  unfold concealerAttackReward
  dsimp only
  simp only [List.length_nil, add_zero]
  generalize hR' : concealerBogusRoute R pos [] = R' at hroute ⊢
  subst hroute
  have hfilt : ((Finset.univ : Finset (Fin R'.length)).filter
      fun m ↦ pos.val ≤ m.val ∧ m.val ≤ pos.val) = {pos} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_singleton]

/-- With no Sybil nodes (`sybils = []`), the applicant net cost equals its honest cost
(`main.tex:707`, `AC(l, 0) = C(l)`). -/
@[simp]
theorem applicantAttackCost_nil (S : RewardScheme Node) (R : ConcealmentRoute Node) :
    applicantAttackCost S R [] = S.cost R := by
  unfold applicantAttackCost applicantBogusRoute
  simp

private theorem card_filter_Icc_fin {n a k : ℕ} (h : a + k < n) :
    ((Finset.univ : Finset (Fin n)).filter fun m ↦ a ≤ m.val ∧ m.val ≤ a + k).card = k + 1 := by
  let f : Fin (k + 1) → Fin n := fun t ↦ ⟨a + t.val, by omega⟩
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ ht
    exact Fin.ext (by have := congrArg Fin.val ht; dsimp [f] at this; omega)
  have hf_img : Finset.univ.image f =
      (Finset.univ : Finset (Fin n)).filter fun m ↦ a ≤ m.val ∧ m.val ≤ a + k := by
    ext m
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨t, rfl⟩
      dsimp [f]
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨⟨m.val - a, by omega⟩, Fin.ext ?_⟩
      dsimp [f]
      omega
  rw [← hf_img, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

private theorem card_filter_lt_fin {n k : ℕ} (h : k ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter fun m ↦ m.val < k).card = k := by
  let f : Fin k → Fin n := fun t ↦ ⟨t.val, by omega⟩
  have hf_inj : Function.Injective f :=
    fun _ _ ht ↦ Fin.ext (by simpa [f] using congrArg Fin.val ht)
  have hf_img : Finset.univ.image f =
      (Finset.univ : Finset (Fin n)).filter fun m ↦ m.val < k := by
    ext m
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨t, rfl⟩
      exact t.isLt
    · intro hm
      exact ⟨⟨m.val, hm⟩, rfl⟩
  rw [← hf_img, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- Under Uniformity, the concealer's net attack reward equals `(k + 1) * R(l + k)`
(`main.tex:704`). -/
theorem concealerAttackReward_eq {S : RewardScheme Node} (hunif : S.IsUniform)
    (R : ConcealmentRoute Node) (pos : Fin R.length) (sybils : List Node)
    (i' : Fin (concealerBogusRoute R pos sybils).length) :
    concealerAttackReward S R pos sybils =
      ((sybils.length + 1 : ℕ) : ℝ) * S.reward (concealerBogusRoute R pos sybils) i' := by
  unfold concealerAttackReward
  dsimp only
  have hcongr : ∀ m ∈ (Finset.univ : Finset (Fin (concealerBogusRoute R pos sybils).length)).filter
      (fun m ↦ pos.val ≤ m.val ∧ m.val ≤ pos.val + sybils.length),
      S.reward (concealerBogusRoute R pos sybils) m =
        S.reward (concealerBogusRoute R pos sybils) i' :=
    fun m _ ↦ hunif _ m i'
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hlt : pos.val + sybils.length < (concealerBogusRoute R pos sybils).length := by
    rw [concealerBogusRoute_length]
    omega
  rw [card_filter_Icc_fin hlt]

/-- Under Zero-sum and Uniformity, the applicant's net attack cost equals
`C(l + k) - k * R(l + k) = l * R(l + k)` (`main.tex:708`). -/
theorem applicantAttackCost_eq {S : RewardScheme Node}
    (hzs : S.IsZeroSum) (hunif : S.IsUniform)
    (R : ConcealmentRoute Node) (sybils : List Node)
    (i' : Fin (applicantBogusRoute R sybils).length) :
    applicantAttackCost S R sybils =
      (R.length : ℝ) * S.reward (applicantBogusRoute R sybils) i' := by
  unfold applicantAttackCost
  dsimp only
  let R' := applicantBogusRoute R sybils
  have hlen' : R'.length = R.length + sybils.length := applicantBogusRoute_length R sybils
  have hcost : S.cost R' = (R'.length : ℝ) * S.reward R' i' := by
    rw [hzs R']
    have heq : ∀ j : Fin R'.length, S.reward R' j = S.reward R' i' := fun j ↦ hunif R' j i'
    simp [heq]
  have hsyb : ∑ m ∈ (Finset.univ : Finset (Fin R'.length)).filter (fun m ↦ m.val < sybils.length),
      S.reward R' m = (sybils.length : ℝ) * S.reward R' i' := by
    have hcongr : ∀ m ∈ (Finset.univ : Finset (Fin R'.length)).filter
        (fun m ↦ m.val < sybils.length), S.reward R' m = S.reward R' i' :=
      fun m _ ↦ hunif R' m i'
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hle : sybils.length ≤ R'.length := by omega
    rw [card_filter_lt_fin hle]
  rw [hcost, hsyb, hlen', Nat.cast_add]
  ring

namespace RewardScheme

/-- A reward scheme prevents concealer edge insertion attacks when no concealer can strictly
increase its net reward by forging Sybil nodes (`main.tex:712`, `CR(l, k) ≤ CR(l, 0)`). -/
def PreventsConcealerAttack (S : RewardScheme Node) : Prop :=
  ∀ (R : ConcealmentRoute Node) (pos : Fin R.length) (sybils : List Node),
    concealerAttackReward S R pos sybils ≤ S.reward R pos

/-- A reward scheme prevents applicant edge insertion attacks when the applicant cannot strictly
reduce its net cost by forging Sybil nodes (`main.tex:714`, `AC(l, k) ≥ AC(l, 0)`). -/
def PreventsApplicantAttack (S : RewardScheme Node) : Prop :=
  ∀ (R : ConcealmentRoute Node) (sybils : List Node),
    S.cost R ≤ applicantAttackCost S R sybils

/-- Restricted concealer attack prevention when forged Sybils must be fresh and pairwise
distinct from each other and from the original route. -/
def PreventsFreshConcealerAttack (S : RewardScheme Node) : Prop :=
  ∀ (R : ConcealmentRoute Node) (pos : Fin R.length) (sybils : List Node),
    sybils.Nodup → (∀ s ∈ sybils, s ∉ R.allNodes) →
      concealerAttackReward S R pos sybils ≤ S.reward R pos

/-- Restricted applicant attack prevention when forged Sybils must be fresh and pairwise
distinct from each other and from the original route. -/
def PreventsFreshApplicantAttack (S : RewardScheme Node) : Prop :=
  ∀ (R : ConcealmentRoute Node) (sybils : List Node),
    sybils.Nodup → (∀ s ∈ sybils, s ∉ R.allNodes) →
      S.cost R ≤ applicantAttackCost S R sybils

/-- Route-length-indexed cost function `C(l)` for a length-dependent scheme, evaluated on a
canonical route `⟨a, List.replicate l a⟩` (`main.tex:699`). -/
def costOfLength (S : RewardScheme Node) (a : Node) (l : ℕ) : ℝ :=
  S.cost ⟨a, List.replicate l a⟩

/-- Route-length-indexed individual reward `R(l) = C(l) / l` (`main.tex:699-700`). -/
noncomputable def rewardOfLength (S : RewardScheme Node) (a : Node) (l : ℕ) : ℝ :=
  S.costOfLength a l / (l : ℝ)

/-- For a length-dependent scheme, `S.cost R = S.costOfLength a R.length`. -/
theorem cost_eq_costOfLength {S : RewardScheme Node} (hld : S.IsLengthDependent)
    (a : Node) (R : ConcealmentRoute Node) :
    S.cost R = S.costOfLength a R.length :=
  hld R ⟨a, List.replicate R.length a⟩ (by simp [ConcealmentRoute.length])

/-- For a zero-sum, length-dependent, uniform scheme, `S.reward R i = S.rewardOfLength a R.length`.
-/
theorem reward_eq_rewardOfLength {S : RewardScheme Node}
    (hzs : S.IsZeroSum) (hld : S.IsLengthDependent) (hunif : S.IsUniform)
    (a : Node) (R : ConcealmentRoute Node) (i : Fin R.length) :
    S.reward R i = S.rewardOfLength a R.length := by
  rw [reward_eq_cost_div_length hzs hunif R i, cost_eq_costOfLength hld a R]
  rfl

end RewardScheme

/-! ### Theorem 3.1: Impossibility Result (`main.tex:686-716`, ) -/

/-- **Theorem 3.1 (`main.tex:686-695`, )**: No reward scheme satisfying
Zero-sum, Length-dependency, Uniformity, and nontriviality (some positive-length route charges a
strictly positive cost / pays a strictly positive reward) can simultaneously prevent edge
insertion attacks by concealer nodes and by the applicant node. -/
theorem mixing_impossibility {S : RewardScheme Node}
    (hzs : S.IsZeroSum) (hld : S.IsLengthDependent) (hunif : S.IsUniform)
    (hpos : ∃ R : ConcealmentRoute Node, 0 < R.length ∧ 0 < S.cost R) :
    ¬ (S.PreventsConcealerAttack ∧ S.PreventsApplicantAttack) := by
  rintro ⟨hconc, happ⟩
  obtain ⟨R, hlen, hcost⟩ := hpos
  let a : Node := R.applicant
  let pos : Fin R.length := ⟨0, hlen⟩
  let sybils : List Node := [a]
  have hR_pos : 0 < S.rewardOfLength a R.length := by
    unfold RewardScheme.rewardOfLength
    rw [← S.cost_eq_costOfLength hld a R]
    exact div_pos hcost (Nat.cast_pos.mpr hlen)
  -- Step 1: Concealer attack prevention implies `2 * R(l + 1) ≤ R(l)` (`main.tex:715`).
  have h1 : 2 * S.rewardOfLength a (R.length + 1) ≤ S.rewardOfLength a R.length := by
    have hc := hconc R pos sybils
    have hlen' : 0 < (concealerBogusRoute R pos sybils).length := by
      rw [concealerBogusRoute_length]; omega
    let i' : Fin (concealerBogusRoute R pos sybils).length := ⟨0, hlen'⟩
    rw [concealerAttackReward_eq hunif R pos sybils i',
      S.reward_eq_rewardOfLength hzs hld hunif a _ i',
      S.reward_eq_rewardOfLength hzs hld hunif a R pos,
      concealerBogusRoute_length] at hc
    simpa [sybils] using hc
  -- Step 2: Applicant attack prevention implies `R(l) ≤ R(l + 1)` (`main.tex:715`).
  have h2 : S.rewardOfLength a R.length ≤ S.rewardOfLength a (R.length + 1) := by
    have ha := happ R sybils
    have hlen' : 0 < (applicantBogusRoute R sybils).length := by
      rw [applicantBogusRoute_length]; omega
    let i' : Fin (applicantBogusRoute R sybils).length := ⟨0, hlen'⟩
    rw [applicantAttackCost_eq hzs hunif R sybils i',
      S.reward_eq_rewardOfLength hzs hld hunif a _ i',
      applicantBogusRoute_length] at ha
    have hcost_eq : S.cost R = (R.length : ℝ) * S.rewardOfLength a R.length := by
      have hr := S.reward_eq_rewardOfLength hzs hld hunif a R pos
      rw [← hr, S.reward_eq_cost_div_length hzs hunif R pos]
      have hne : (R.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hlen)
      exact (mul_div_cancel₀ _ hne).symm
    rw [hcost_eq] at ha
    have hlen_pos : (0 : ℝ) < (R.length : ℝ) := Nat.cast_pos.mpr hlen
    exact le_of_mul_le_mul_left (by simpa [sybils] using ha) hlen_pos
  -- Step 3: `2 * R(l) ≤ 2 * R(l + 1) ≤ R(l)` contradicts `R(l) > 0`.
  linarith

/-- Sharp implication without positivity: any zero-sum, length-dependent, uniform scheme that
prevents both attacks must have nonpositive costs and rewards on every positive-length route. -/
theorem preventsBoth_imp_nonpos {S : RewardScheme Node}
    (hzs : S.IsZeroSum) (hld : S.IsLengthDependent) (hunif : S.IsUniform)
    (hboth : S.PreventsConcealerAttack ∧ S.PreventsApplicantAttack)
    (R : ConcealmentRoute Node) (hlen : 0 < R.length) :
    S.cost R ≤ 0 ∧ ∀ i : Fin R.length, S.reward R i ≤ 0 := by
  have hcost : S.cost R ≤ 0 := by
    by_contra hgt
    push Not at hgt
    exact mixing_impossibility hzs hld hunif ⟨R, hlen, hgt⟩ hboth
  refine ⟨hcost, fun i ↦ ?_⟩
  rw [S.reward_eq_cost_div_length hzs hunif R i]
  exact div_nonpos_of_nonpos_of_nonneg hcost (Nat.cast_nonneg _)

/-- Exact characterization for nonnegative reward schemes: a zero-sum, length-dependent, uniform
scheme with nonnegative costs prevents both attacks if and only if its cost is zero on every
positive-length route. -/
theorem preventsBoth_iff_zero_of_nonneg {S : RewardScheme Node}
    (hzs : S.IsZeroSum) (hld : S.IsLengthDependent) (hunif : S.IsUniform)
    (hnonneg : ∀ R : ConcealmentRoute Node, 0 ≤ S.cost R) :
    (S.PreventsConcealerAttack ∧ S.PreventsApplicantAttack) ↔
      ∀ R : ConcealmentRoute Node, 0 < R.length → S.cost R = 0 := by
  constructor
  · intro hboth R hlen
    exact le_antisymm (preventsBoth_imp_nonpos hzs hld hunif hboth R hlen).1 (hnonneg R)
  · intro hzero
    have hrzero : ∀ (R : ConcealmentRoute Node) (i : Fin R.length), S.reward R i = 0 := by
      intro R i
      rw [S.reward_eq_cost_div_length hzs hunif R i, hzero R i.pos, zero_div]
    constructor
    · intro R pos sybils
      unfold concealerAttackReward
      dsimp only
      rw [Finset.sum_eq_zero (fun m _ ↦ hrzero _ m), hrzero R pos]
    · intro R sybils
      unfold applicantAttackCost
      dsimp only
      rw [Finset.sum_eq_zero (fun m _ ↦ hrzero _ m), sub_zero]
      by_cases hlen : R.length = 0
      · have h0 : S.cost R = 0 := by
          rw [hzs R]
          simp [hlen]
        rw [h0]
        exact hnonneg _
      · rw [hzero R (Nat.pos_of_ne_zero hlen)]
        exact hnonneg _

/-- Fresh-Sybil strengthening of Theorem 3.1: when the network has infinitely many node identities
(`[Infinite Node]`), impossibility holds even if attackers may only forge fresh, pairwise-distinct
Sybil nodes disjoint from the original route. -/
theorem mixing_impossibility_fresh_sybils [Infinite Node] {S : RewardScheme Node}
    (hzs : S.IsZeroSum) (hld : S.IsLengthDependent) (hunif : S.IsUniform)
    (hpos : ∃ R : ConcealmentRoute Node, 0 < R.length ∧ 0 < S.cost R) :
    ¬ (S.PreventsFreshConcealerAttack ∧ S.PreventsFreshApplicantAttack) := by
  rintro ⟨hconc, happ⟩
  obtain ⟨R, hlen, hcost⟩ := hpos
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset R.allNodes.toFinset
  have hs_not_mem : s ∉ R.allNodes := by simpa using hs
  let a : Node := R.applicant
  let pos : Fin R.length := ⟨0, hlen⟩
  let sybils : List Node := [s]
  have hnodup : sybils.Nodup := List.nodup_singleton s
  have hfresh : ∀ x ∈ sybils, x ∉ R.allNodes := by
    intro x hx
    simp only [sybils, List.mem_singleton] at hx
    rwa [hx]
  have hR_pos : 0 < S.rewardOfLength a R.length := by
    unfold RewardScheme.rewardOfLength
    rw [← S.cost_eq_costOfLength hld a R]
    exact div_pos hcost (Nat.cast_pos.mpr hlen)
  have h1 : 2 * S.rewardOfLength a (R.length + 1) ≤ S.rewardOfLength a R.length := by
    have hc := hconc R pos sybils hnodup hfresh
    have hlen' : 0 < (concealerBogusRoute R pos sybils).length := by
      rw [concealerBogusRoute_length]; omega
    let i' : Fin (concealerBogusRoute R pos sybils).length := ⟨0, hlen'⟩
    rw [concealerAttackReward_eq hunif R pos sybils i',
      S.reward_eq_rewardOfLength hzs hld hunif a _ i',
      S.reward_eq_rewardOfLength hzs hld hunif a R pos,
      concealerBogusRoute_length] at hc
    simpa [sybils] using hc
  have h2 : S.rewardOfLength a R.length ≤ S.rewardOfLength a (R.length + 1) := by
    have ha := happ R sybils hnodup hfresh
    have hlen' : 0 < (applicantBogusRoute R sybils).length := by
      rw [applicantBogusRoute_length]; omega
    let i' : Fin (applicantBogusRoute R sybils).length := ⟨0, hlen'⟩
    rw [applicantAttackCost_eq hzs hunif R sybils i',
      S.reward_eq_rewardOfLength hzs hld hunif a _ i',
      applicantBogusRoute_length] at ha
    have hcost_eq : S.cost R = (R.length : ℝ) * S.rewardOfLength a R.length := by
      have hr := S.reward_eq_rewardOfLength hzs hld hunif a R pos
      rw [← hr, S.reward_eq_cost_div_length hzs hunif R pos]
      have hne : (R.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hlen)
      exact (mul_div_cancel₀ _ hne).symm
    rw [hcost_eq] at ha
    exact le_of_mul_le_mul_left (by simpa [sybils] using ha) (Nat.cast_pos.mpr hlen)
  linarith

/-- Bonus strengthening: because the first concealer (`pos = 0`) and the applicant produce the
exact same bogus route `⟨R.applicant, sybils ++ R.concealers⟩`, Zero-sum and Uniformity alone
already imply impossibility on any positive-cost route of positive length. -/
theorem mixing_impossibility_without_lengthDependency {S : RewardScheme Node}
    (hzs : S.IsZeroSum) (hunif : S.IsUniform)
    (hpos : ∃ R : ConcealmentRoute Node, 0 < R.length ∧ 0 < S.cost R) :
    ¬ (S.PreventsConcealerAttack ∧ S.PreventsApplicantAttack) := by
  rintro ⟨hconc, happ⟩
  obtain ⟨R, hlen, hcost⟩ := hpos
  let pos : Fin R.length := ⟨0, hlen⟩
  let sybils : List Node := [R.applicant]
  have hsame : concealerBogusRoute R pos sybils = applicantBogusRoute R sybils := by
    unfold concealerBogusRoute applicantBogusRoute
    simp [pos]
  have hlen' : 0 < (applicantBogusRoute R sybils).length := by
    rw [applicantBogusRoute_length]; omega
  let i' : Fin (applicantBogusRoute R sybils).length := ⟨0, hlen'⟩
  have hr_pos : 0 < S.reward R pos := by
    rw [S.reward_eq_cost_div_length hzs hunif R pos]
    exact div_pos hcost (Nat.cast_pos.mpr hlen)
  have h1 : 2 * S.reward (applicantBogusRoute R sybils) i' ≤ S.reward R pos := by
    have hc := hconc R pos sybils
    have hlen_c : 0 < (concealerBogusRoute R pos sybils).length := by
      rw [hsame]; exact hlen'
    let ic : Fin (concealerBogusRoute R pos sybils).length := ⟨0, hlen_c⟩
    rw [concealerAttackReward_eq hunif R pos sybils ic] at hc
    have hrew : S.reward (concealerBogusRoute R pos sybils) ic =
        S.reward (applicantBogusRoute R sybils) i' := by
      cases hsame
      rfl
    rw [hrew] at hc
    simpa [sybils] using hc
  have h2 : S.reward R pos ≤ S.reward (applicantBogusRoute R sybils) i' := by
    have ha := happ R sybils
    rw [applicantAttackCost_eq hzs hunif R sybils i'] at ha
    have hcost_eq : S.cost R = (R.length : ℝ) * S.reward R pos := by
      rw [S.reward_eq_cost_div_length hzs hunif R pos]
      have hne : (R.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hlen)
      exact (mul_div_cancel₀ _ hne).symm
    rw [hcost_eq] at ha
    exact le_of_mul_le_mul_left ha (Nat.cast_pos.mpr hlen)
  linarith

/-! ### Formalization-Note Counterexample & Hypothesis Sharpness Witnesses -/

/-- The identically zero reward scheme: `C(R) = 0` and `Rᵢ = 0` for every route. -/
def zeroRewardScheme (Node : Type u) : RewardScheme Node where
  cost _ := 0
  reward _ _ := 0

/-- **Formalization-note witness for Theorem 3.1 (`main.tex:686-716`)**: without requiring a
strictly positive reward, `zeroRewardScheme` satisfies Zero-sum, Length-dependency, and Uniformity
while simultaneously preventing both concealer and applicant edge insertion attacks under the
non-strict inequalities `CR(l, k) ≤ CR(l, 0)` and `AC(l, k) ≥ AC(l, 0)`. -/
theorem zeroRewardScheme_preventsBoth (Node : Type u) :
    (zeroRewardScheme Node).IsZeroSum ∧
      (zeroRewardScheme Node).IsLengthDependent ∧
      (zeroRewardScheme Node).IsUniform ∧
      (zeroRewardScheme Node).PreventsConcealerAttack ∧
      (zeroRewardScheme Node).PreventsApplicantAttack := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R; simp [zeroRewardScheme]
  · intro _ _ _; rfl
  · intro _ _ _; rfl
  · intro R pos sybils
    simp [concealerAttackReward, zeroRewardScheme]
  · intro R sybils
    simp [applicantAttackCost, zeroRewardScheme]

/-- Concrete nontrivial scheme satisfying all hypotheses of `mixing_impossibility`: constant unit
cost `C(R) = 1` split uniformly (`Rᵢ = 1 / l`) across `l > 0` concealers (and `0` for `l = 0`). -/
noncomputable def unitUniformScheme (Node : Type u) : RewardScheme Node where
  cost R := if R.length = 0 then 0 else 1
  reward R _ := 1 / (R.length : ℝ)

/-- Non-degenerate joint-hypothesis witness for Theorem 3.1 (`mixing_impossibility`): over `ℕ`
nodes, `unitUniformScheme ℕ` satisfies Zero-sum, Length-dependency, Uniformity, and strictly
positive cost on the length-2 route `(0, [1, 2])`. -/
theorem positiveUniformZeroSumScheme_witness :
    (unitUniformScheme ℕ).IsZeroSum ∧
      (unitUniformScheme ℕ).IsLengthDependent ∧
      (unitUniformScheme ℕ).IsUniform ∧
      ∃ R : ConcealmentRoute ℕ, 0 < R.length ∧ 0 < (unitUniformScheme ℕ).cost R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R
    unfold unitUniformScheme
    by_cases h0 : R.length = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hne : (R.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      field_simp
  · intro R₁ R₂ hlen
    simp [unitUniformScheme, hlen]
  · intro _ _ _; rfl
  · refine ⟨⟨0, [1, 2]⟩, by decide, ?_⟩
    simp [unitUniformScheme, ConcealmentRoute.length]

/-- Non-zero-sum reward scheme (`main.tex:724`, relaxing Zero-sum): the applicant pays `C(l) = l`
while each concealer receives `R(l) = 1 / 2^l` (the surplus is removed from circulation). -/
noncomputable def relaxZeroSumScheme (Node : Type u) : RewardScheme Node where
  cost R := (R.length : ℝ)
  reward R _ := 1 / (2 : ℝ) ^ R.length

private theorem nat_succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

/-- **Sharpness of Zero-sum (`main.tex:724`)**: `relaxZeroSumScheme` is length-dependent,
uniform, strictly positive on every positive-length route, and simultaneously prevents BOTH
concealer and applicant edge insertion attacks. -/
theorem relaxZeroSumScheme_preventsBoth (Node : Type u) :
    (relaxZeroSumScheme Node).IsLengthDependent ∧
      (relaxZeroSumScheme Node).IsUniform ∧
      (∀ R : ConcealmentRoute Node, 0 < R.length →
        0 < (relaxZeroSumScheme Node).cost R ∧
          ∀ i : Fin R.length, 0 < (relaxZeroSumScheme Node).reward R i) ∧
      (relaxZeroSumScheme Node).PreventsConcealerAttack ∧
      (relaxZeroSumScheme Node).PreventsApplicantAttack := by
  have hunif : (relaxZeroSumScheme Node).IsUniform := fun _ _ _ ↦ rfl
  refine ⟨fun _ _ hlen ↦ by simp [relaxZeroSumScheme, hlen], hunif, ?_, ?_, ?_⟩
  · intro R hlen
    refine ⟨Nat.cast_pos.mpr hlen, fun _ ↦ ?_⟩
    unfold relaxZeroSumScheme
    positivity
  · intro R pos sybils
    have hpos_lt : pos.val < R.length := pos.isLt
    have hlen' : 0 < (concealerBogusRoute R pos sybils).length := by
      rw [concealerBogusRoute_length]; omega
    let i' : Fin (concealerBogusRoute R pos sybils).length := ⟨0, hlen'⟩
    rw [concealerAttackReward_eq hunif R pos sybils i']
    simp only [relaxZeroSumScheme, concealerBogusRoute_length, pow_add]
    have hk : ((sybils.length + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ sybils.length := by
      exact_mod_cast nat_succ_le_two_pow sybils.length
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ R.length * (2 : ℝ) ^ sybils.length := by positivity
    rw [mul_one_div, div_le_div_iff₀ hpow_pos (by positivity)]
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) R.length]
  · intro R sybils
    unfold applicantAttackCost
    dsimp only
    set R' := applicantBogusRoute R sybils with hR'
    have hsyb : ∑ m ∈ (Finset.univ : Finset (Fin R'.length)).filter (fun m ↦ m.val < sybils.length),
        (relaxZeroSumScheme Node).reward R' m =
          (sybils.length : ℝ) * (1 / (2 : ℝ) ^ (R.length + sybils.length)) := by
      have hcongr : ∀ m ∈ (Finset.univ : Finset (Fin R'.length)).filter
          (fun m ↦ m.val < sybils.length),
          (relaxZeroSumScheme Node).reward R' m = 1 / (2 : ℝ) ^ (R.length + sybils.length) := by
        intro m _
        simp [relaxZeroSumScheme, hR']
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      have hle : sybils.length ≤ R'.length := by rw [hR', applicantBogusRoute_length]; omega
      rw [card_filter_lt_fin hle]
    rw [hsyb]
    simp only [relaxZeroSumScheme, hR', applicantBogusRoute_length, Nat.cast_add]
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (R.length + sybils.length) :=
      one_le_pow₀ (by norm_num)
    have hfrac_le : (1 : ℝ) / (2 : ℝ) ^ (R.length + sybils.length) ≤ 1 :=
      div_le_one_of_le₀ hpow_ge (by positivity)
    have hk_le : (sybils.length : ℝ) * (1 / (2 : ℝ) ^ (R.length + sybils.length)) ≤
        (sybils.length : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) sybils.length]
    linarith

/-- Non-uniform zero-sum length-dependent reward scheme: charges `C(l) = 1` (for `l > 0`) and
pays the entire reward to the last concealer node `r_l`. -/
def lastConcealerScheme (Node : Type u) : RewardScheme Node where
  cost R := if R.length = 0 then 0 else 1
  reward R i := if i.val + 1 = R.length then 1 else 0

private theorem sum_ite_last_eq_one {n : ℕ} (hn : 0 < n) :
    ∑ m : Fin n, (if m.val + 1 = n then (1 : ℝ) else 0) = 1 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  rw [Finset.sum_eq_single last]
  · simp [last]; omega
  · intro m _ hm
    have hne : m.val + 1 ≠ n := fun heq ↦ hm (Fin.ext (by dsimp [last]; omega))
    simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ last) hnot

/-- **Sharpness of Uniformity**: `lastConcealerScheme` is zero-sum, length-dependent, charges a
strictly positive cost on every positive-length route, and simultaneously prevents BOTH concealer
and applicant edge insertion attacks. -/
theorem lastConcealerScheme_preventsBoth (Node : Type u) :
    (lastConcealerScheme Node).IsZeroSum ∧
      (lastConcealerScheme Node).IsLengthDependent ∧
      (∀ R : ConcealmentRoute Node, 0 < R.length → 0 < (lastConcealerScheme Node).cost R) ∧
      (lastConcealerScheme Node).PreventsConcealerAttack ∧
      (lastConcealerScheme Node).PreventsApplicantAttack := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R
    unfold lastConcealerScheme
    by_cases h0 : R.length = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      exact (sum_ite_last_eq_one (Nat.pos_of_ne_zero h0)).symm
  · intro R₁ R₂ hlen
    simp [lastConcealerScheme, hlen]
  · intro R hlen
    simp [lastConcealerScheme, Nat.ne_of_gt hlen]
  · intro R pos sybils
    unfold concealerAttackReward lastConcealerScheme
    dsimp only
    set R' := concealerBogusRoute R pos sybils with hR'
    have hlen' : R'.length = R.length + sybils.length := concealerBogusRoute_length R pos sybils
    by_cases hlast : pos.val + 1 = R.length
    · simp only [hlast, ↓reduceIte]
      have hsub : ((Finset.univ : Finset (Fin R'.length)).filter
          fun m ↦ pos.val ≤ m.val ∧ m.val ≤ pos.val + sybils.length).sum
          (fun m ↦ if m.val + 1 = R'.length then (1 : ℝ) else 0) ≤
          ∑ m : Fin R'.length, (if m.val + 1 = R'.length then (1 : ℝ) else 0) :=
        Finset.sum_le_univ_sum_of_nonneg fun m ↦ by split_ifs <;> norm_num
      have hpos_lt : pos.val < R.length := pos.isLt
      have htot := sum_ite_last_eq_one (n := R'.length) (by omega)
      linarith
    · simp only [hlast, ↓reduceIte]
      have hzero : ∀ m ∈ (Finset.univ : Finset (Fin R'.length)).filter
          (fun m ↦ pos.val ≤ m.val ∧ m.val ≤ pos.val + sybils.length),
          (if m.val + 1 = R'.length then (1 : ℝ) else 0) = 0 := by
        intro m hm
        have hm' := (Finset.mem_filter.mp hm).2
        have hne : m.val + 1 ≠ R'.length := by
          have hlt := pos.isLt
          omega
        simp [hne]
      rw [Finset.sum_eq_zero hzero]
  · intro R sybils
    unfold applicantAttackCost lastConcealerScheme
    dsimp only
    set R' := applicantBogusRoute R sybils with hR'
    have hlen' : R'.length = R.length + sybils.length := applicantBogusRoute_length R sybils
    by_cases h0 : R.length = 0
    · simp only [h0, ↓reduceIte]
      by_cases hk : sybils.length = 0
      · have h0' : R'.length = 0 := by omega
        simp [h0']
      · have hne' : R'.length ≠ 0 := by omega
        simp only [hne', ↓reduceIte]
        have hsub : ∑ m ∈ (Finset.univ : Finset (Fin R'.length)).filter
            (fun m ↦ m.val < sybils.length),
            (if m.val + 1 = R'.length then (1 : ℝ) else 0) ≤
            ∑ m : Fin R'.length, (if m.val + 1 = R'.length then (1 : ℝ) else 0) :=
          Finset.sum_le_univ_sum_of_nonneg fun m ↦ by split_ifs <;> norm_num
        have htot := sum_ite_last_eq_one (n := R'.length) (by omega)
        linarith
    · have hne' : R'.length ≠ 0 := by omega
      simp only [h0, hne', ↓reduceIte]
      have hzero : ∀ m ∈ (Finset.univ : Finset (Fin R'.length)).filter
          (fun m ↦ m.val < sybils.length),
          (if m.val + 1 = R'.length then (1 : ℝ) else 0) = 0 := by
        intro m hm
        have hm' : m.val < sybils.length := (Finset.mem_filter.mp hm).2
        have hne : m.val + 1 ≠ R'.length := by omega
        simp [hne]
      rw [Finset.sum_eq_zero hzero, sub_zero]

end Papers.arxiv_2101_00851
