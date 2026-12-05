module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Kang Huang, Daniel E.
   Quevedo, Branka Vucetic, Yonghui Li, Wanchun Liu, "Deep Reinforcement Learning for Wireless
   Scheduling in Distributed Networked Control", arXiv:2109.12562 (v5),
   https://arxiv.org/abs/2109.12562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12562.CostExpansions
public import Papers.arxiv_2109_12562.MdpDefs
public import Papers.arxiv_2109_12562.MdpLaw
public import Papers.arxiv_2109_12562.StabilitySufficiency

/-!
# Positive-Probability Warm-Up Prefix Construction (`sec:MDP`)

Constructs an explicit finite warm-up horizon `k₀`, deterministic round-robin schedule `a₀`,
reception pattern `(β₀, γ₀)`, valid pre-decision AoI state `ext₀` (with all entries bounded by
`{1, ..., k₀}`), and channel-factored event `E₀` of strictly positive probability whenever every
plant has at least one uplink and one downlink frequency with positive success probability.

## Main declarations

- `Papers.«arxiv-2109.12562».exists_warmup_of_pos_probs`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2109.12562v5`, Section IV-C):
  warm-up realization of a valid pre-decision AoI history `ValidPreHistory`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_12562

/-! ### Single-link deterministic schedules and warm-up prefix existence -/

section WarmupExistence

private def singleUplinkSched (N M : ℕ) (m : Fin M) (i : Fin N) : SchedAction N M where
  alloc m' := if m' = m then (i : ℤ) + 1 else 0
  bounds m' := by split_ifs <;> omega
  injOn m₁ m₂ hne h0 heq := by
    by_cases h1 : m₁ = m <;> by_cases h2 : m₂ = m
    · exact (hne (h1.trans h2.symm)).elim
    · simp only [h1, ↓reduceIte, h2] at heq
      omega
    · simp only [h1, ↓reduceIte] at h0
      exact h0 rfl
    · simp only [h1, ↓reduceIte] at h0
      exact h0 rfl

private def singleDownlinkSched (N M : ℕ) (m : Fin M) (i : Fin N) : SchedAction N M where
  alloc m' := if m' = m then -((i : ℤ) + 1) else 0
  bounds m' := by split_ifs <;> omega
  injOn m₁ m₂ hne h0 heq := by
    by_cases h1 : m₁ = m <;> by_cases h2 : m₂ = m
    · exact (hne (h1.trans h2.symm)).elim
    · simp only [h1, ↓reduceIte, h2] at heq
      omega
    · simp only [h1, ↓reduceIte] at h0
      exact h0 rfl
    · simp only [h1, ↓reduceIte] at h0
      exact h0 rfl

private lemma singleUplinkSched_uplinkFreq {N M : ℕ} (m : Fin M) (i j : Fin N) :
    (singleUplinkSched N M m i).uplinkFreq j = if j = i then some m else none := by
  split_ifs with hj
  · subst hj; rw [SchedAction.uplinkFreq_eq_some_iff, SchedAction.isUplink_iff]
    simp [singleUplinkSched]
  · cases h : (singleUplinkSched N M m i).uplinkFreq j with
    | none => rfl
    | some m' =>
      rw [SchedAction.uplinkFreq_eq_some_iff, SchedAction.isUplink_iff] at h
      dsimp only [singleUplinkSched] at h
      split_ifs at h with hm
      · exfalso; exact hj (Fin.ext (by omega))
      · exfalso; omega

private lemma singleUplinkSched_downlinkFreq {N M : ℕ} (m : Fin M) (i j : Fin N) :
    (singleUplinkSched N M m i).downlinkFreq j = none := by
  cases h : (singleUplinkSched N M m i).downlinkFreq j with
  | none => rfl
  | some m' =>
    rw [SchedAction.downlinkFreq_eq_some_iff, SchedAction.isDownlink_iff] at h
    dsimp only [singleUplinkSched] at h
    split_ifs at h <;> omega

private lemma singleDownlinkSched_uplinkFreq {N M : ℕ} (m : Fin M) (i j : Fin N) :
    (singleDownlinkSched N M m i).uplinkFreq j = none := by
  cases h : (singleDownlinkSched N M m i).uplinkFreq j with
  | none => rfl
  | some m' =>
    rw [SchedAction.uplinkFreq_eq_some_iff, SchedAction.isUplink_iff] at h
    dsimp only [singleDownlinkSched] at h
    split_ifs at h <;> omega

private lemma singleDownlinkSched_downlinkFreq {N M : ℕ} (m : Fin M) (i j : Fin N) :
    (singleDownlinkSched N M m i).downlinkFreq j = if j = i then some m else none := by
  split_ifs with hj
  · subst hj; rw [SchedAction.downlinkFreq_eq_some_iff, SchedAction.isDownlink_iff]
    simp [singleDownlinkSched]
  · cases h : (singleDownlinkSched N M m i).downlinkFreq j with
    | none => rfl
    | some m' =>
      rw [SchedAction.downlinkFreq_eq_some_iff, SchedAction.isDownlink_iff] at h
      dsimp only [singleDownlinkSched] at h
      split_ifs at h with hm
      · exfalso; exact hj (Fin.ext (by omega))
      · exfalso; omega

/-- **Warm-up prefix existence**: whenever every plant `i` has at least one uplink frequency and
one downlink frequency with strictly positive success probability, there exist a finite warm-up
horizon `k₀`, deterministic schedule `a₀`, reception pattern `(β₀, γ₀)`, valid pre-decision
state `ext₀` (with all entries in `{1, ..., k₀}`), and channel-factored event `E₀` of strictly
positive probability `0 < P.real E₀`. -/
theorem exists_warmup_of_pos_probs {net : WncsNetwork} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (R : WncsRealization net Ω P)
    (hpos : ∀ i : Fin net.N, (∃ m : Fin net.M, 0 < net.xiS m i) ∧
      (∃ m : Fin net.M, 0 < net.xiC m i)) :
    ∃ (k₀ : ℕ) (a₀ : ℕ → SchedAction net.N net.M) (β₀ γ₀ : Fin net.N → ℕ → Bool)
      (t₀ : (i : Fin net.N) → Fin ((net.plants i).v + 3) → ℕ)
      (s₀ : (i : Fin net.N) → Fin ((net.plants i).v + 2) → ℕ)
      (ext₀ : WncsMdpState net) (E₀ : Set Ω),
      1 ≤ k₀ ∧
      (∀ i, ValidPreHistory (net.plants i).v (β₀ i) (γ₀ i) k₀ (t₀ i) (s₀ i) (ext₀ i)) ∧
      (∀ i, (∀ j, 1 ≤ (ext₀ i).tau j ∧ (ext₀ i).tau j ≤ k₀) ∧
        (∀ j, 1 ≤ (ext₀ i).eta j ∧ (ext₀ i).eta j ≤ k₀)) ∧
      0 < P.real E₀ ∧
      (∃ A₀ : Set ((idx : chanTimeRangeIndices net 0 k₀) → WncsShockType net idx.1),
        MeasurableSet A₀ ∧
        E₀ = (fun ω (idx : chanTimeRangeIndices net 0 k₀) ↦ localShockFun R idx.1 ω) ⁻¹' A₀) ∧
      (∀ ω ∈ E₀, ∀ i : Fin net.N, ∀ t < k₀,
        schedBeta R (a₀ t) t i ω = β₀ i t ∧ schedGamma R (a₀ t) t i ω = γ₀ i t) := by
  classical
  let fS : Fin net.N → Fin net.M := fun i ↦ (hpos i).1.choose
  let fC : Fin net.N → Fin net.M := fun i ↦ (hpos i).2.choose
  have hfS : ∀ i, 0 < net.xiS (fS i) i := fun i ↦ (hpos i).1.choose_spec
  have hfC : ∀ i, 0 < net.xiC (fC i) i := fun i ↦ (hpos i).2.choose_spec
  let maxV : ℕ := Finset.univ.sup fun i : Fin net.N ↦ (net.plants i).v
  have hle_maxV : ∀ i : Fin net.N, (net.plants i).v ≤ maxV := fun i ↦
    Finset.le_sup (f := fun j : Fin net.N ↦ (net.plants j).v) (Finset.mem_univ i)
  let K : ℕ := maxV + 2
  let k₀ : ℕ := 2 * (K * net.N)
  have hk₀_pos : 1 ≤ k₀ := by
    have := net.hN
    dsimp only [k₀, K]
    nlinarith
  let roundIdx : ℕ → ℕ := fun t ↦ (t / 2) / net.N
  let plantIdx : ℕ → Fin net.N := fun t ↦ ⟨(t / 2) % net.N, Nat.mod_lt _ net.hN⟩
  let a₀ : ℕ → SchedAction net.N net.M := fun t ↦
    if t % 2 = 0 then singleUplinkSched net.N net.M (fS (plantIdx t)) (plantIdx t)
    else singleDownlinkSched net.N net.M (fC (plantIdx t)) (plantIdx t)
  let β₀ : Fin net.N → ℕ → Bool := fun i t ↦
    decide (t < k₀ ∧ t % 2 = 0 ∧ plantIdx t = i)
  let γ₀ : Fin net.N → ℕ → Bool := fun i t ↦
    decide (t < k₀ ∧ t % 2 = 1 ∧ plantIdx t = i)
  let slot (r : ℕ) (i : Fin net.N) : ℕ := 2 * (r * net.N + i.1)
  have hslot_lt : ∀ r < K, ∀ i : Fin net.N, slot r i + 1 < k₀ := fun r hr i ↦ by
    dsimp only [slot, k₀]
    have hi := i.isLt
    have h1 : r * net.N + i.1 + 1 ≤ K * net.N := by nlinarith
    omega
  have hβ_slot : ∀ r < K, ∀ i : Fin net.N, β₀ i (slot r i) = true := fun r hr i ↦ by
    simp only [β₀, decide_eq_true_eq]
    have hlt := hslot_lt r hr i
    dsimp only [slot, k₀] at hlt
    dsimp only [slot]
    refine ⟨by omega, by omega, Fin.ext ?_⟩
    dsimp only [plantIdx]
    rw [Nat.mul_div_right _ two_pos, Nat.mul_comm r net.N, Nat.mul_add_mod,
      Nat.mod_eq_of_lt i.isLt]
  have hγ_slot : ∀ r < K, ∀ i : Fin net.N, γ₀ i (slot r i + 1) = true := fun r hr i ↦ by
    simp only [γ₀, decide_eq_true_eq]
    have hlt := hslot_lt r hr i
    dsimp only [slot, k₀] at hlt
    dsimp only [slot]
    refine ⟨by omega, by omega, Fin.ext ?_⟩
    dsimp only [plantIdx]
    rw [Nat.mul_add_div two_pos, show 1 / 2 = 0 by decide, add_zero, Nat.mul_comm r net.N,
      Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  have hβ_none_between : ∀ (i : Fin net.N) {r₁ r₂ t : ℕ},
      slot r₁ i < t → t < slot (r₁ + 1) i → β₀ i t = false := fun i r₁ r₂ t h1 h2 ↦ by
    simp only [β₀, decide_eq_false_iff_not, not_and]
    intro _ hmod hpi
    have hdiv : t / 2 = roundIdx t * net.N + (plantIdx t).1 := by
      dsimp only [roundIdx, plantIdx]
      rw [Nat.mul_comm (t / 2 / net.N) net.N]
      exact (Nat.div_add_mod (t / 2) net.N).symm
    rw [hpi] at hdiv
    have ht_eq : t = slot (roundIdx t) i := by dsimp only [slot]; omega
    dsimp only [slot] at h1 h2 ht_eq
    have : r₁ < roundIdx t ∧ roundIdx t < r₁ + 1 := by
      have hi := i.isLt
      constructor <;> nlinarith
    omega
  have hγ_none_between : ∀ (i : Fin net.N) {r₁ t : ℕ},
      slot r₁ i + 1 < t → t < slot (r₁ + 1) i + 1 → γ₀ i t = false := fun i r₁ t h1 h2 ↦ by
    simp only [γ₀, decide_eq_false_iff_not, not_and]
    intro _ hmod hpi
    have hdiv : t / 2 = roundIdx t * net.N + (plantIdx t).1 := by
      dsimp only [roundIdx, plantIdx]
      rw [Nat.mul_comm (t / 2 / net.N) net.N]
      exact (Nat.div_add_mod (t / 2) net.N).symm
    rw [hpi] at hdiv
    have ht_eq : t = slot (roundIdx t) i + 1 := by dsimp only [slot]; omega
    dsimp only [slot] at h1 h2 ht_eq
    have : r₁ < roundIdx t ∧ roundIdx t < r₁ + 1 := by
      have hi := i.isLt
      constructor <;> nlinarith
    omega
  let t₀ (i : Fin net.N) (j : Fin ((net.plants i).v + 3)) : ℕ :=
    if j.1 = 0 then k₀ else slot (K - j.1) i + 1
  let s₀ (i : Fin net.N) (j : Fin ((net.plants i).v + 2)) : ℕ :=
    if j.1 = 0 then slot (K - 1) i else slot (K - j.1) i
  let ext₀ : WncsMdpState net := fun i ↦
    ⟨fun j ↦ t₀ i j.castSucc - s₀ i j, fun j ↦ t₀ i j.castSucc - t₀ i j.succ⟩
  have hPre₀ : ∀ i : Fin net.N,
      ValidPreHistory (net.plants i).v (β₀ i) (γ₀ i) k₀ (t₀ i) (s₀ i) (ext₀ i) := by
    intro i
    have hv_le := hle_maxV i
    have hi := i.isLt
    refine ValidPreHistory.ofTimestamps
      ⟨rfl, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j r h1 h2 ↦ ?_,
        fun j ↦ ?_, fun j r h1 h2 ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · dsimp only [t₀]
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp only [Fin.val_castSucc, Fin.val_zero, ↓reduceIte, Fin.val_succ]
        exact hslot_lt (K - 1) (by omega) i
      · simp only [Fin.val_castSucc, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
        have hj' : j'.1 + 2 ≤ K := by have := j'.isLt; dsimp only [K]; omega
        dsimp only [slot]
        have : K - (j'.1 + 1 + 1) < K - (j'.1 + 1) := by omega
        nlinarith
    · dsimp only [s₀, t₀]
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp only [Fin.val_zero, ↓reduceIte, Fin.val_castSucc]
        exact Nat.lt_of_succ_lt (hslot_lt (K - 1) (by omega) i)
      · simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Fin.val_castSucc]
        omega
    · dsimp only [s₀]
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp only [Fin.val_zero, ↓reduceIte]; exact hβ_slot (K - 1) (by omega) i
      · simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
        exact hβ_slot (K - (j'.1 + 1)) (by have := j'.isLt; dsimp only [K]; omega) i
    · dsimp only [s₀, t₀] at h1 h2
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp only [Fin.val_zero, ↓reduceIte, Fin.val_castSucc] at h1 h2
        simp only [β₀, decide_eq_false_iff_not, not_and]
        intro _ hmod hpi
        have hdiv : r / 2 = roundIdx r * net.N + (plantIdx r).1 := by
          dsimp only [roundIdx, plantIdx]
          rw [Nat.mul_comm (r / 2 / net.N) net.N]
          exact (Nat.div_add_mod (r / 2) net.N).symm
        rw [hpi] at hdiv
        have hr_eq : r = slot (roundIdx r) i := by dsimp only [slot]; omega
        rw [hr_eq] at h1 h2
        dsimp only [slot, k₀] at h1 h2
        have hgt : K - 1 < roundIdx r := by nlinarith
        have hlt : roundIdx r < K := by nlinarith
        omega
      · simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Fin.val_castSucc] at h1 h2
        omega
    · dsimp only [t₀]
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
      exact hγ_slot (K - (j.1 + 1)) (by have := j.isLt; dsimp only [K]; omega) i
    · dsimp only [t₀] at h1 h2
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Nat.add_one_ne_zero,
          ↓reduceIte] at h1 h2
        simp only [γ₀, decide_eq_false_iff_not, not_and]
        intro _ hmod hpi
        have hdiv : r / 2 = roundIdx r * net.N + (plantIdx r).1 := by
          dsimp only [roundIdx, plantIdx]
          rw [Nat.mul_comm (r / 2 / net.N) net.N]
          exact (Nat.div_add_mod (r / 2) net.N).symm
        rw [hpi] at hdiv
        have hr_eq : r = slot (roundIdx r) i + 1 := by dsimp only [slot]; omega
        rw [hr_eq] at h1 h2
        dsimp only [slot, k₀] at h1 h2
        have hgt : K - 1 < roundIdx r := by nlinarith
        have hlt : roundIdx r < K := by nlinarith
        omega
      · simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Fin.val_castSucc] at h1 h2
        have hj' : j'.1 + 2 ≤ K := by have := j'.isLt; dsimp only [K]; omega
        have hstep : K - (j'.1 + 1 + 1) + 1 = K - (j'.1 + 1) := by omega
        rw [← hstep] at h2
        exact hγ_none_between i h1 h2
  let E₀ : Set Ω := {ω | ∀ (r : Fin K) (i : Fin net.N),
    R.chS (fS i) i (slot r.1 i) ω = true ∧ R.chC (fC i) i (slot r.1 i + 1) ω = true}
  have hbds : ∀ i : Fin net.N,
      (∀ j, 1 ≤ (ext₀ i).tau j ∧ (ext₀ i).tau j ≤ k₀) ∧
      (∀ j, 1 ≤ (ext₀ i).eta j ∧ (ext₀ i).eta j ≤ k₀) := fun i ↦ by
    refine ⟨fun j ↦ ⟨(hPre₀ i).toTimestamps.tau_pos j, ?_⟩,
      fun j ↦ ⟨(hPre₀ i).toTimestamps.eta_pos j, ?_⟩⟩
    · have hle : t₀ i j.castSucc ≤ t₀ i 0 :=
        (hPre₀ i).toTimestamps.t_anti (Nat.zero_le _) j.castSucc.isLt
      rw [(hPre₀ i).toTimestamps.ht0] at hle
      rw [(hPre₀ i).toTimestamps.htau j]; omega
    · have hle : t₀ i j.castSucc ≤ t₀ i 0 :=
        (hPre₀ i).toTimestamps.t_anti (Nat.zero_le _) j.castSucc.isLt
      rw [(hPre₀ i).toTimestamps.ht0] at hle
      rw [(hPre₀ i).toTimestamps.heta j]; omega
  let ι := Fin K × Fin net.N × Bool
  let loc : ι → Bool × Fin net.M × Fin net.N × ℕ
    | (r, i, false) => (false, fS i, i, slot r.1 i)
    | (r, i, true) => (true, fC i, i, slot r.1 i + 1)
  have hE₀_eq : E₀ = {ω | ∀ u ∈ (Finset.univ : Finset ι),
      (if (loc u).1 then R.chC (loc u).2.1 (loc u).2.2.1 (loc u).2.2.2 ω
       else R.chS (loc u).2.1 (loc u).2.2.1 (loc u).2.2.2 ω) = true} := by
    ext ω; simp only [E₀, Set.mem_ofPred_eq, Finset.mem_univ, forall_true_left]
    exact ⟨fun h (r, i, d) ↦ by cases d <;> simp [loc, h r i],
      fun h r i ↦ ⟨by simpa [loc] using h (r, i, false), by simpa [loc] using h (r, i, true)⟩⟩
  have hinj : ∀ u₁ ∈ (Finset.univ : Finset ι), ∀ u₂ ∈ (Finset.univ : Finset ι),
      ((loc u₁).1, (loc u₁).2.2.1, (loc u₁).2.2.2) =
        ((loc u₂).1, (loc u₂).2.2.1, (loc u₂).2.2.2) → u₁ = u₂ := by
    rintro ⟨r₁, i₁, b₁⟩ _ ⟨r₂, i₂, b₂⟩ _ h
    rcases b₁ <;> rcases b₂ <;>
      simp only [loc, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false] at h
    · have hi : i₁ = i₂ := h.2.1
      subst hi
      dsimp only [slot] at h
      have hr : r₁ = r₂ := Fin.ext (by
        have := net.hN; nlinarith [h.2.2])
      subst hr; rfl
    · exact h.1.elim
    · exact h.1.elim
    · have hi : i₁ = i₂ := h.2.1
      subst hi
      dsimp only [slot] at h
      have hr : r₁ = r₂ := Fin.ext (by
        have := net.hN; nlinarith [h.2.2])
      subst hr; rfl
  have hP_pos : 0 < P.real E₀ := by
    rw [hE₀_eq, finset_chan_prob R loc (fun _ ↦ true) Finset.univ hinj]
    refine Finset.prod_pos fun (r, i, b) _ ↦ ?_
    cases b <;> simp only [loc, ↓reduceIte, Bool.false_eq_true]
    · rw [chS_probReal_eq]; simp [hfS i]
    · rw [chC_probReal_eq]; simp [hfC i]
  have hE₀_fac : ∃ A₀ : Set ((idx : chanTimeRangeIndices net 0 k₀) → WncsShockType net idx.1),
      MeasurableSet A₀ ∧
      E₀ = (fun ω (idx : chanTimeRangeIndices net 0 k₀) ↦ localShockFun R idx.1 ω) ⁻¹' A₀ := by
    let memS (r : Fin K) (i : Fin net.N) :
        (Sum.inr (Sum.inr (Sum.inr (Sum.inl (fS i, i, slot r.1 i)))) : WncsShockIdx net.N net.M) ∈
          chanTimeRangeIndices net 0 k₀ :=
      (mem_chanTimeRangeIndices_iff _ _ _ _).mpr
        ⟨Nat.zero_le _, by have := hslot_lt r.1 r.isLt i; omega⟩
    let memC (r : Fin K) (i : Fin net.N) :
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (fC i, i, slot r.1 i + 1)))) :
            WncsShockIdx net.N net.M) ∈
          chanTimeRangeIndices net 0 k₀ :=
      (mem_chanTimeRangeIndices_iff _ _ _ _).mpr ⟨Nat.zero_le _, hslot_lt r.1 r.isLt i⟩
    let A₀ : Set ((idx : chanTimeRangeIndices net 0 k₀) → WncsShockType net idx.1) :=
      {p | ∀ (r : Fin K) (i : Fin net.N), p ⟨_, memS r i⟩ = true ∧ p ⟨_, memC r i⟩ = true}
    have hA₀ : MeasurableSet A₀ := by
      have hA_eq : A₀ = ⋂ r : Fin K, ⋂ i : Fin net.N,
          ((fun p ↦ p ⟨_, memS r i⟩) ⁻¹' {true} ∩ (fun p ↦ p ⟨_, memC r i⟩) ⁻¹' {true}) := by
        ext p; simp [A₀]
      rw [hA_eq]
      exact MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun i ↦
        ((measurable_pi_apply _ .of_discrete).inter (measurable_pi_apply _ .of_discrete))
    refine ⟨A₀, hA₀, ?_⟩
    ext ω; simp [E₀, A₀]
  have hmatch : ∀ ω ∈ E₀, ∀ i : Fin net.N, ∀ t < k₀,
      schedBeta R (a₀ t) t i ω = β₀ i t ∧ schedGamma R (a₀ t) t i ω = γ₀ i t := by
    intro ω hω i t ht
    have hround : roundIdx t < K := by
      dsimp only [roundIdx, k₀]
      rw [Nat.div_lt_iff_lt_mul net.hN]
      omega
    have hrem : t % 2 = 0 ∨ t % 2 = 1 := Nat.mod_two_eq_zero_or_one t
    rcases hrem with h0 | h1
    · have ht_eq : slot (roundIdx t) (plantIdx t) = t := by
        dsimp only [slot, roundIdx, plantIdx]
        have hdiv := Nat.div_add_mod (t / 2) net.N
        rw [Nat.mul_comm] at hdiv
        omega
      have ha : a₀ t = singleUplinkSched net.N net.M (fS (plantIdx t)) (plantIdx t) := by
        simp [a₀, h0]
      refine ⟨?_, ?_⟩
      · rw [schedBeta_def, ha, singleUplinkSched_uplinkFreq]
        by_cases hpi : plantIdx t = i
        · subst hpi
          have hch := (hω ⟨roundIdx t, hround⟩ (plantIdx t)).1
          rw [ht_eq] at hch
          simpa [β₀, ht, h0] using hch
        · simp [β₀, h0, hpi, Ne.symm hpi]
      · rw [schedGamma_def, ha, singleUplinkSched_downlinkFreq]
        simp [γ₀, h0]
    · have ht_eq : slot (roundIdx t) (plantIdx t) + 1 = t := by
        dsimp only [slot, roundIdx, plantIdx]
        have hdiv := Nat.div_add_mod (t / 2) net.N
        rw [Nat.mul_comm] at hdiv
        omega
      have ha : a₀ t = singleDownlinkSched net.N net.M (fC (plantIdx t)) (plantIdx t) := by
        simp [a₀, h1]
      refine ⟨?_, ?_⟩
      · rw [schedBeta_def, ha, singleDownlinkSched_uplinkFreq]
        simp [β₀, h1]
      · rw [schedGamma_def, ha, singleDownlinkSched_downlinkFreq]
        by_cases hpi : plantIdx t = i
        · subst hpi
          have hch := (hω ⟨roundIdx t, hround⟩ (plantIdx t)).2
          rw [ht_eq] at hch
          simpa [γ₀, ht, h1] using hch
        · simp [γ₀, h1, hpi, Ne.symm hpi]
  exact ⟨k₀, a₀, β₀, γ₀, t₀, s₀, ext₀, E₀, hk₀_pos, hPre₀, hbds, hP_pos, hE₀_fac, hmatch⟩

end WarmupExistence

end Papers.arxiv_2109_12562
