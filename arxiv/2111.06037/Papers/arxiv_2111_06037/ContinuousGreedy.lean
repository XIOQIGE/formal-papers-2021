module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, "Constrained Stochastic
   Submodular Maximization with State-Dependent Costs", arXiv:2111.06037 (v1),
   https://arxiv.org/abs/2111.06037. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06037.MultilinearExtension

/-!
# Continuous Optimization Phase and Stochastic Continuous Greedy Guarantee

This module formalizes Section 3 and Corollary 1 of Shaojie Tang, *Constrained Stochastic
Submodular Maximization with State-Dependent Costs* (`arXiv:2111.06037v1`), under standard Lean
axioms:

1. **Time-indexed continuous relaxation (`P1` and scaled `P1`)**: maximum item processing cost
   `maxItemCost`, expected truncated cost `expectedTruncCost`, marginal selection vector
   `scheduleMarginal`, prefix sums `schedulePrefixSum`, and feasibility predicates
   `IsScaledP1Feasible` and `IsP1Feasible`.
2. **Policy-to-schedule embedding**: deterministic selection start times
   `AdaptivePolicyFrom.itemStartTime` and expected time-indexed schedule `policySchedule`, proving
   P1-feasibility `policySchedule_isP1Feasible` and the multilinear gradient inequality
   `expectedUtility_sub_multilinearExtension_le`.
3. **Continuous greedy algorithm (`\label{lem:kao}` and `\label{coro:kao}`)**: existence of a
   linear-maximizing P1 schedule (`exists_p1_linear_max`), discrete-time continuous greedy iterates
   `continuousGreedyIterate`, and the `(1 - e^{-l} - ε)` approximation guarantee
   `continuousGreedy_exists_approx` (and its `l = min β (1 / 4)` specialization
   `continuousGreedy_min_beta_quarter`).
-/

public section

namespace Papers.arxiv_2111_06037

open scoped BigOperators ENNReal
open ProbabilityTheory

/-! ### Time-indexed relaxation `P1` and scaled `P1` -/

section P1Relaxation

variable {I : Type*} {B C : ℕ}

/-- Maximum cost `max_{s ∈ [B]} c_i(s)` of item `i` across all positive states (returning `0` when
`B = 0`). Under Assumption 1 (`Monotone (c i)`), this equals `c_i(B)`. -/
def maxItemCost (c : I → Fin B → ℕ) (i : I) : ℕ :=
  Finset.univ.sup fun s : Fin B ↦ c i s

/-- Unfolding formula for `maxItemCost`. -/
lemma maxItemCost_def (c : I → Fin B → ℕ) (i : I) :
    maxItemCost c i = Finset.univ.sup fun s : Fin B ↦ c i s := by
  unfold maxItemCost
  rfl

/-- Every positive state `s : Fin B` has cost at most `maxItemCost c i`. -/
lemma cost_le_maxItemCost (c : I → Fin B → ℕ) (i : I) (s : Fin B) :
    c i s ≤ maxItemCost c i :=
  Finset.le_sup (Finset.mem_univ s)

/-- Expected truncated cost `E[min{c_i(φ(i)), t}] = ∑_{s ∈ [B]} p_i(s) min{c_i(s), t}`. -/
noncomputable def expectedTruncCost (p : I → PMF (Fin B)) (c : I → Fin B → ℕ)
    (i : I) (t : ℕ) : ℝ :=
  ∑ s : Fin B, (p i s).toReal * (min (c i s) t : ℝ)

/-- Unfolding formula for `expectedTruncCost`. -/
lemma expectedTruncCost_def (p : I → PMF (Fin B)) (c : I → Fin B → ℕ) (i : I) (t : ℕ) :
    expectedTruncCost p c i t = ∑ s : Fin B, (p i s).toReal * (min (c i s) t : ℝ) := by
  unfold expectedTruncCost
  rfl

/-- `expectedTruncCost` is always nonnegative. -/
lemma expectedTruncCost_nonneg (p : I → PMF (Fin B)) (c : I → Fin B → ℕ) (i : I) (t : ℕ) :
    0 ≤ expectedTruncCost p c i t :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Marginal selection probability `x̄(i) = ∑_{t} x(i, t)` of a time-indexed schedule `x`. -/
def scheduleMarginal (x : I → Fin (C + 1) → ℝ) (i : I) : ℝ :=
  ∑ t : Fin (C + 1), x i t

/-- Unfolding formula for `scheduleMarginal`. -/
lemma scheduleMarginal_def (x : I → Fin (C + 1) → ℝ) (i : I) :
    scheduleMarginal x i = ∑ t : Fin (C + 1), x i t := by
  unfold scheduleMarginal
  rfl

/-- Cumulative selection mass `∑_{t' ≤ t} x(i, t')` of item `i` up to time slot `t`. -/
def schedulePrefixSum (x : I → Fin (C + 1) → ℝ) (i : I) (t : ℕ) : ℝ :=
  ∑ t' : Fin (C + 1), if t'.val ≤ t then x i t' else 0

/-- Unfolding formula for `schedulePrefixSum`. -/
lemma schedulePrefixSum_def (x : I → Fin (C + 1) → ℝ) (i : I) (t : ℕ) :
    schedulePrefixSum x i t = ∑ t' : Fin (C + 1), if t'.val ≤ t then x i t' else 0 := by
  unfold schedulePrefixSum
  rfl

/-- For entrywise nonnegative schedules, `scheduleMarginal x i` is nonnegative. -/
lemma scheduleMarginal_nonneg {x : I → Fin (C + 1) → ℝ} (hx0 : ∀ i t, 0 ≤ x i t) (i : I) :
    0 ≤ scheduleMarginal x i :=
  Finset.sum_nonneg fun t _ ↦ hx0 i t

/-- For entrywise nonnegative schedules, `schedulePrefixSum x i t` is nonnegative. -/
lemma schedulePrefixSum_nonneg {x : I → Fin (C + 1) → ℝ} (hx0 : ∀ i t, 0 ≤ x i t)
    (i : I) (t : ℕ) : 0 ≤ schedulePrefixSum x i t :=
  Finset.sum_nonneg fun t' _ ↦ by split_ifs; exacts [hx0 i t', le_rfl]

/-- For entrywise nonnegative schedules, `schedulePrefixSum x i t ≤ scheduleMarginal x i`. -/
lemma schedulePrefixSum_le_scheduleMarginal {x : I → Fin (C + 1) → ℝ}
    (hx0 : ∀ i t, 0 ≤ x i t) (i : I) (t : ℕ) :
    schedulePrefixSum x i t ≤ scheduleMarginal x i :=
  Finset.sum_le_sum fun t' _ ↦ by split_ifs; exacts [le_rfl, hx0 i t']

/-- `scheduleMarginal` is linear in `x`. -/
lemma scheduleMarginal_add (x y : I → Fin (C + 1) → ℝ) (i : I) :
    scheduleMarginal (x + y) i = scheduleMarginal x i + scheduleMarginal y i := by
  simp [scheduleMarginal_def, Finset.sum_add_distrib]

/-- `scheduleMarginal` commutes with scalar multiplication. -/
lemma scheduleMarginal_smul (a : ℝ) (x : I → Fin (C + 1) → ℝ) (i : I) :
    scheduleMarginal (a • x) i = a * scheduleMarginal x i := by
  simp [scheduleMarginal_def, Finset.mul_sum]

/-- `schedulePrefixSum` is linear in `x`. -/
lemma schedulePrefixSum_add (x y : I → Fin (C + 1) → ℝ) (i : I) (t : ℕ) :
    schedulePrefixSum (x + y) i t = schedulePrefixSum x i t + schedulePrefixSum y i t := by
  simp only [schedulePrefixSum_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t' _ ↦ by split_ifs <;> ring

/-- `schedulePrefixSum` commutes with scalar multiplication. -/
lemma schedulePrefixSum_smul (a : ℝ) (x : I → Fin (C + 1) → ℝ) (i : I) (t : ℕ) :
    schedulePrefixSum (a • x) i t = a * schedulePrefixSum x i t := by
  simp only [schedulePrefixSum_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t' _ ↦ by split_ifs <;> ring

/-- Feasibility of a time-indexed schedule `x : I → Fin (C + 1) → ℝ` for the `l`-scaled
continuous relaxation of `P1`:
1. Entrywise nonnegativity `0 ≤ x i t`.
2. Horizon validity: `x i t = 0` whenever `t + maxItemCost c i > C`.
3. Marginal upper bound `scheduleMarginal x i ≤ l`.
4. Scaled outer polytope membership `scheduleMarginal x ∈ scaledOuterPolytope outerFamily l`.
5. Scaled truncated-cost constraint `(C1)`:
   `∑ i, expectedTruncCost p c i t * schedulePrefixSum x i t ≤ l * (2 * t)` for all `t ≤ C`. -/
def IsScaledP1Feasible [Fintype I] [DecidableEq I]
    (outerFamily : Set (Finset I)) (p : I → PMF (Fin B)) (c : I → Fin B → ℕ)
    (C : ℕ) (l : ℝ) (x : I → Fin (C + 1) → ℝ) : Prop :=
  (∀ i t, 0 ≤ x i t) ∧
    (∀ i t, C < t.val + maxItemCost c i → x i t = 0) ∧
    (∀ i, scheduleMarginal x i ≤ l) ∧
    scheduleMarginal x ∈ scaledOuterPolytope outerFamily l ∧
    (∀ t : Fin (C + 1),
      ∑ i : I, expectedTruncCost p c i t.val * schedulePrefixSum x i t.val ≤
        l * (2 * (t.val : ℝ)))

/-- Unfolding formula for `IsScaledP1Feasible`. -/
lemma isScaledP1Feasible_def [Fintype I] [DecidableEq I]
    (outerFamily : Set (Finset I)) (p : I → PMF (Fin B)) (c : I → Fin B → ℕ)
    (C : ℕ) (l : ℝ) (x : I → Fin (C + 1) → ℝ) :
    IsScaledP1Feasible outerFamily p c C l x =
      ((∀ i t, 0 ≤ x i t) ∧
        (∀ i t, C < t.val + maxItemCost c i → x i t = 0) ∧
        (∀ i, scheduleMarginal x i ≤ l) ∧
        scheduleMarginal x ∈ scaledOuterPolytope outerFamily l ∧
        (∀ t : Fin (C + 1),
          ∑ i : I, expectedTruncCost p c i t.val * schedulePrefixSum x i t.val ≤
            l * (2 * (t.val : ℝ)))) := by
  unfold IsScaledP1Feasible
  rfl

/-- Feasibility of a time-indexed schedule `x` in the unscaled continuous program `P1` (`l = 1`). -/
def IsP1Feasible [Fintype I] [DecidableEq I]
    (outerFamily : Set (Finset I)) (p : I → PMF (Fin B)) (c : I → Fin B → ℕ)
    (C : ℕ) (x : I → Fin (C + 1) → ℝ) : Prop :=
  IsScaledP1Feasible outerFamily p c C 1 x

/-- Unfolding formula for `IsP1Feasible`. -/
lemma isP1Feasible_def [Fintype I] [DecidableEq I]
    (outerFamily : Set (Finset I)) (p : I → PMF (Fin B)) (c : I → Fin B → ℕ)
    (C : ℕ) (x : I → Fin (C + 1) → ℝ) :
    IsP1Feasible outerFamily p c C x = IsScaledP1Feasible outerFamily p c C 1 x := by
  unfold IsP1Feasible
  rfl

/-- The zero schedule is `0`-scaled P1 feasible whenever `∅ ∈ outerFamily`. -/
lemma isScaledP1Feasible_zero [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} (hempty : ∅ ∈ outerFamily)
    (p : I → PMF (Fin B)) (c : I → Fin B → ℕ) (C : ℕ) :
    IsScaledP1Feasible outerFamily p c C 0 0 := by
  refine ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl, fun _ ↦ by simp [scheduleMarginal_def], ?_, ?_⟩
  · refine mem_scaledOuterPolytope_iff.mpr ⟨0, zero_mem_outerPolytope hempty, ?_⟩
    ext i
    simp [scheduleMarginal_def]
  · intro t
    simp [schedulePrefixSum_def]

/-- The zero schedule is P1 feasible whenever `∅ ∈ outerFamily`. -/
lemma isP1Feasible_zero [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} (hempty : ∅ ∈ outerFamily)
    (p : I → PMF (Fin B)) (c : I → Fin B → ℕ) (C : ℕ) :
    IsP1Feasible outerFamily p c C 0 := by
  refine ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl, fun _ ↦ by simp [scheduleMarginal_def], ?_, ?_⟩
  · refine mem_scaledOuterPolytope_iff.mpr ⟨0, zero_mem_outerPolytope hempty, ?_⟩
    ext i
    simp [scheduleMarginal_def]
  · intro t
    simp [schedulePrefixSum_def]

/-- Adding `δ • z` (with `δ ≥ 0` and `IsP1Feasible ... z`) to an `l`-scaled P1-feasible schedule
`x` yields an `(l + δ)`-scaled P1-feasible schedule `x + δ • z`. -/
lemma isScaledP1Feasible_add_smul [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} {p : I → PMF (Fin B)} {c : I → Fin B → ℕ} {C : ℕ}
    {l δ : ℝ} (hl : 0 ≤ l) (hδ : 0 ≤ δ)
    {x z : I → Fin (C + 1) → ℝ}
    (hx : IsScaledP1Feasible outerFamily p c C l x)
    (hz : IsP1Feasible outerFamily p c C z) :
    IsScaledP1Feasible outerFamily p c C (l + δ) (x + δ • z) := by
  rcases hx with ⟨hx0, hx_hor, hx_le, hx_poly, hx_c1⟩
  rcases hz with ⟨hz0, hz_hor, hz_le, hz_poly, hz_c1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i t
    exact add_nonneg (hx0 i t) (mul_nonneg hδ (hz0 i t))
  · intro i t ht
    simp [hx_hor i t ht, hz_hor i t ht]
  · intro i
    rw [scheduleMarginal_add, scheduleMarginal_smul]
    have h2 : δ * scheduleMarginal z i ≤ δ := by
      simpa using mul_le_mul_of_nonneg_left (hz_le i) hδ
    exact add_le_add (hx_le i) h2
  · obtain ⟨ux, hux, hux_eq⟩ := mem_scaledOuterPolytope_iff.mp hx_poly
    obtain ⟨uz, huz, huz_eq⟩ := mem_scaledOuterPolytope_iff.mp hz_poly
    by_cases hld : l + δ = 0
    · have hl0 : l = 0 := le_antisymm (by linarith) hl
      have hδ0 : δ = 0 := le_antisymm (by linarith) hδ
      subst hl0 hδ0
      refine mem_scaledOuterPolytope_iff.mpr ⟨ux, hux, ?_⟩
      ext i
      simp [← congr_fun hux_eq i]
    · have hld_pos : 0 < l + δ := lt_of_le_of_ne (add_nonneg hl hδ) (Ne.symm hld)
      have hconv := (convex_outerPolytope outerFamily) hux huz
        (div_nonneg hl hld_pos.le) (div_nonneg hδ hld_pos.le)
        (by rw [← add_div, div_self hld])
      refine mem_scaledOuterPolytope_iff.mpr ⟨_, hconv, ?_⟩
      ext i
      have hi1 := congr_fun hux_eq i
      have hi2 := congr_fun huz_eq i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
      rw [scheduleMarginal_add, scheduleMarginal_smul, ← hi1, ← hi2]
      field_simp [hld]
  · intro t
    have hsum : (∑ i : I, expectedTruncCost p c i t.val *
        schedulePrefixSum (x + δ • z) i t.val) =
        (∑ i : I, expectedTruncCost p c i t.val * schedulePrefixSum x i t.val) +
          δ * (∑ i : I, expectedTruncCost p c i t.val * schedulePrefixSum z i t.val) := by
      simp_rw [schedulePrefixSum_add, schedulePrefixSum_smul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ ?_)
      ring
    rw [hsum]
    have h2 : δ * (∑ i : I, expectedTruncCost p c i t.val * schedulePrefixSum z i t.val) ≤
        δ * (1 * (2 * (t.val : ℝ))) :=
      mul_le_mul_of_nonneg_left (hz_c1 t) hδ
    linarith [hx_c1 t]

end P1Relaxation

/-! ### Policy-to-schedule embedding -/

section PolicySchedule

variable {I : Type*} {B C : ℕ}

/-- Cumulative processing cost at which a continuation policy `π : AdaptivePolicyFrom I B S`
selects item `j`, starting from cumulative cost `elapsed` on realization `φ`. -/
def AdaptivePolicyFrom.itemStartTime [DecidableEq I]
    (c : I → Fin B → ℕ) {S : Finset I} (elapsed : ℕ) :
    AdaptivePolicyFrom I B S → (I → Fin B) → I → Option ℕ
  | .stop, _, _ => none
  | .select i _ next, φ, j =>
    if j = i then some elapsed
    else (next (φ i)).itemStartTime c (elapsed + c i (φ i)) φ j

/-- For `j ∉ S`, `π.itemStartTime c elapsed φ j` is `some _` if and only if
`j ∈ π.selectedSet φ`. -/
lemma AdaptivePolicyFrom.itemStartTime_isSome_iff [DecidableEq I]
    (c : I → Fin B → ℕ) {S : Finset I} (elapsed : ℕ)
    (π : AdaptivePolicyFrom I B S) (φ : I → Fin B) {j : I} (hj : j ∉ S) :
    (π.itemStartTime c elapsed φ j).isSome ↔ j ∈ π.selectedSet φ := by
  induction π generalizing elapsed with
  | stop => simp [AdaptivePolicyFrom.itemStartTime, hj]
  | select i hi next ih =>
    simp only [AdaptivePolicyFrom.itemStartTime, AdaptivePolicyFrom.selectedSet_select]
    by_cases hji : j = i
    · subst hji
      simp [next (φ j) |>.subset_selectedSet φ (Finset.mem_insert_self j _)]
    · simp only [hji, ↓reduceIte]
      refine ih (φ i) (elapsed := elapsed + c i (φ i)) (fun hmem ↦ ?_)
      simp only [Finset.mem_insert] at hmem
      rcases hmem with rfl | hmem
      · exact hji rfl
      · exact hj hmem

/-- For `j ∉ S`, `π.itemStartTime c elapsed φ j` does not depend on `φ j`. -/
lemma AdaptivePolicyFrom.itemStartTime_update_self [DecidableEq I]
    (c : I → Fin B → ℕ) {S : Finset I} (elapsed : ℕ)
    (π : AdaptivePolicyFrom I B S) (φ : I → Fin B) {j : I} (hj : j ∉ S) (s : Fin B) :
    π.itemStartTime c elapsed (Function.update φ j s) j =
      π.itemStartTime c elapsed φ j := by
  induction π generalizing elapsed with
  | stop => rfl
  | select i hi next ih =>
    simp only [AdaptivePolicyFrom.itemStartTime]
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji, ↓reduceIte, Function.update_of_ne (Ne.symm hji)]
      refine ih (φ i) (elapsed := elapsed + c i (φ i)) (fun hmem ↦ ?_)
      simp only [Finset.mem_insert] at hmem
      rcases hmem with rfl | hmem
      · exact hji rfl
      · exact hj hmem

/-- Consequently, for `j ∉ S`, membership `j ∈ π.selectedSet φ` does not depend on `φ j`. -/
lemma AdaptivePolicyFrom.mem_selectedSet_update_self [DecidableEq I]
    {S : Finset I} (π : AdaptivePolicyFrom I B S) (φ : I → Fin B) {j : I} (hj : j ∉ S)
    (s : Fin B) :
    j ∈ π.selectedSet (Function.update φ j s) ↔ j ∈ π.selectedSet φ := by
  let c₀ : I → Fin B → ℕ := fun _ _ ↦ 0
  rw [← π.itemStartTime_isSome_iff c₀ 0 _ hj, ← π.itemStartTime_isSome_iff c₀ 0 φ hj,
    π.itemStartTime_update_self c₀ 0 φ hj s]

/-- If `π` respects budget `C` from `(S, elapsed)` on all realizations agreeing with `φ` on `S`,
then every item `j ∉ S` with start time `t` satisfies `t + maxItemCost c j ≤ C`. -/
lemma AdaptivePolicyFrom.itemStartTime_add_maxItemCost_le [DecidableEq I]
    (c : I → Fin B → ℕ) {C : ℕ} {S : Finset I} (elapsed : ℕ)
    (π : AdaptivePolicyFrom I B S) (φ : I → Fin B)
    (hbud : ∀ φ' : I → Fin B, (∀ k ∈ S, φ' k = φ k) →
      elapsed + ∑ k ∈ π.selectedSet φ' \ S, c k (φ' k) ≤ C)
    {j : I} (hj : j ∉ S) {t : ℕ}
    (ht : π.itemStartTime c elapsed φ j = some t) :
    t + maxItemCost c j ≤ C := by
  induction π generalizing elapsed φ with
  | stop => simp [AdaptivePolicyFrom.itemStartTime] at ht
  | @select S' i hi next ih =>
    simp only [AdaptivePolicyFrom.itemStartTime] at ht
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, Option.some.injEq] at ht
      subst ht
      have hs_bound : ∀ s : Fin B, elapsed + c j s ≤ C := by
        intro s
        let φ' := Function.update φ j s
        have hagree : ∀ k ∈ S', φ' k = φ k := fun k hk ↦
          Function.update_of_ne (f := φ) (fun (h : k = j) ↦ hj (h ▸ hk)) s
        have hj_mem : j ∈ (next s).selectedSet φ' \ S' :=
          Finset.mem_sdiff.mpr ⟨(next s).subset_selectedSet φ' (Finset.mem_insert_self j S'), hj⟩
        have hle : c j s ≤ ∑ k ∈ (next s).selectedSet φ' \ S', c k (φ' k) := by
          have h1 : c j (φ' j) ≤ ∑ k ∈ (next s).selectedSet φ' \ S', c k (φ' k) :=
            Finset.single_le_sum (f := fun k ↦ c k (φ' k)) (fun _ _ ↦ Nat.zero_le _) hj_mem
          simpa [φ'] using h1
        have hb := hbud φ' hagree
        simp only [AdaptivePolicyFrom.selectedSet_select] at hb
        dsimp only [φ'] at hb hle
        rw [Function.update_self] at hb
        exact Nat.le_trans (Nat.add_le_add_left hle elapsed) hb
      rw [maxItemCost_def]
      by_cases hB : Nonempty (Fin B)
      · have hsup_le : (Finset.univ.sup fun s : Fin B ↦ c j s) ≤ C - elapsed :=
          Finset.sup_le fun s _ ↦ by have := hs_bound s; omega
        have h0 : elapsed ≤ C := by
          obtain ⟨s₀⟩ := hB
          have := hs_bound s₀
          omega
        omega
      · have hemp : (Finset.univ : Finset (Fin B)) = ∅ :=
          Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hB)
        simp only [hemp, Finset.sup_empty, bot_eq_zero', add_zero]
        have hb := hbud φ (fun _ _ ↦ rfl)
        omega
    · simp only [hji, ↓reduceIte] at ht
      refine ih (φ i) (elapsed := elapsed + c i (φ i)) φ (fun φ' hagree ↦ ?_) (fun hmem ↦ ?_) ht
      · have hagree' : ∀ k ∈ S', φ' k = φ k := fun k hk ↦
          hagree k (Finset.mem_insert_of_mem hk)
        have hφ'i : φ' i = φ i := hagree i (Finset.mem_insert_self i S')
        have hb := hbud φ' hagree'
        simp only [AdaptivePolicyFrom.selectedSet_select, hφ'i] at hb
        have hdecomp : (next (φ i)).selectedSet φ' \ S' =
            insert i ((next (φ i)).selectedSet φ' \ insert i S') := by
          ext k
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨hk1, hk2⟩
            by_cases hki : k = i
            · exact Or.inl hki
            · exact Or.inr ⟨hk1, not_or.mpr ⟨hki, hk2⟩⟩
          · rintro (hki | ⟨hk1, hk2⟩)
            · subst hki
              exact ⟨(next (φ k)).subset_selectedSet _ (Finset.mem_insert_self k S'), hi⟩
            · exact ⟨hk1, (not_or.mp hk2).2⟩
        have hnotmem : i ∉ (next (φ i)).selectedSet φ' \ insert i S' := by simp
        rw [hdecomp, Finset.sum_insert hnotmem, hφ'i] at hb
        linarith
      · simp only [Finset.mem_insert] at hmem
        rcases hmem with rfl | hmem
        · exact hji rfl
        · exact hj hmem

/-- Along any deterministic execution of `π` on realization `φ`, the sum of `min(c_j(φ(j)), T)`
over items starting at or before `T` is bounded by `2 * T - elapsed` when `elapsed ≤ T` (and `0`
otherwise). -/
lemma AdaptivePolicyFrom.sum_truncCost_le [DecidableEq I]
    (c : I → Fin B → ℕ) {S : Finset I} (elapsed : ℕ)
    (π : AdaptivePolicyFrom I B S) (φ : I → Fin B) (T : ℕ) :
    (∑ j ∈ π.selectedSet φ \ S,
      match π.itemStartTime c elapsed φ j with
      | some t => if t ≤ T then min (c j (φ j)) T else 0
      | none => 0) ≤ if elapsed ≤ T then 2 * T - elapsed else 0 := by
  induction π generalizing elapsed with
  | stop => simp
  | @select S' i hi next ih =>
    simp only [AdaptivePolicyFrom.selectedSet_select]
    have hdecomp : (next (φ i)).selectedSet φ \ S' =
        insert i ((next (φ i)).selectedSet φ \ insert i S') := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨hk1, hk2⟩
        by_cases hki : k = i
        · exact Or.inl hki
        · exact Or.inr ⟨hk1, not_or.mpr ⟨hki, hk2⟩⟩
      · rintro (hki | ⟨hk1, hk2⟩)
        · subst hki
          exact ⟨(next (φ k)).subset_selectedSet _ (Finset.mem_insert_self k S'), hi⟩
        · exact ⟨hk1, (not_or.mp hk2).2⟩
    have hnotmem : i ∉ (next (φ i)).selectedSet φ \ insert i S' := by simp
    rw [hdecomp, Finset.sum_insert hnotmem]
    have hhead : (match (AdaptivePolicyFrom.select i hi next).itemStartTime c elapsed φ i with
        | some t => if t ≤ T then min (c i (φ i)) T else 0
        | none => 0) = if elapsed ≤ T then min (c i (φ i)) T else 0 := by
      simp [AdaptivePolicyFrom.itemStartTime]
    have htail : (∑ j ∈ (next (φ i)).selectedSet φ \ insert i S',
        match (AdaptivePolicyFrom.select i hi next).itemStartTime c elapsed φ j with
        | some t => if t ≤ T then min (c j (φ j)) T else 0
        | none => 0) =
        ∑ j ∈ (next (φ i)).selectedSet φ \ insert i S',
          match AdaptivePolicyFrom.itemStartTime c (elapsed + c i (φ i)) (next (φ i)) φ j with
          | some t => if t ≤ T then min (c j (φ j)) T else 0
          | none => 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := fun h ↦
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_insert.mpr (Or.inl h))
      simp [AdaptivePolicyFrom.itemStartTime, hji]
    rw [hhead, htail]
    have hrec : (∑ j ∈ (next (φ i)).selectedSet φ \ insert i S',
        match AdaptivePolicyFrom.itemStartTime c (elapsed + c i (φ i)) (next (φ i)) φ j with
        | some t => if t ≤ T then min (c j (φ j)) T else 0
        | none => 0) ≤ if elapsed + c i (φ i) ≤ T then 2 * T - (elapsed + c i (φ i)) else 0 :=
      ih (φ i) (elapsed := elapsed + c i (φ i))
    by_cases hel : elapsed ≤ T
    · simp only [hel, ↓reduceIte] at hrec ⊢
      by_cases hel2 : elapsed + c i (φ i) ≤ T
      · simp only [hel2, ↓reduceIte] at hrec
        have hmin : min (c i (φ i)) T = c i (φ i) := min_eq_left (by omega)
        rw [hmin]
        omega
      · simp only [hel2, ↓reduceIte] at hrec
        have hmin : min (c i (φ i)) T ≤ T := min_le_right _ _
        omega
    · simp only [hel, ↓reduceIte] at hrec ⊢
      have hel2 : ¬ elapsed + c i (φ i) ≤ T := by omega
      simp only [hel2, ↓reduceIte] at hrec
      omega

/-- Expected time-indexed schedule `x^*(i, t) = Pr_{Φ ~ p}[startTime(π, Φ, i) = some t]` induced
by a deterministic adaptive policy `π`. -/
noncomputable def policySchedule [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (c : I → Fin B → ℕ) (C : ℕ)
    (π : AdaptivePolicy I B) (i : I) (t : Fin (C + 1)) : ℝ :=
  ∑ φ : I → Fin B, (prodPMF p φ).toReal *
    (if π.itemStartTime c 0 φ i = some t.val then (1 : ℝ) else 0)

/-- Unfolding formula for `policySchedule`. -/
lemma policySchedule_def [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (c : I → Fin B → ℕ) (C : ℕ)
    (π : AdaptivePolicy I B) (i : I) (t : Fin (C + 1)) :
    policySchedule p c C π i t =
      ∑ φ : I → Fin B, (prodPMF p φ).toReal *
        (if π.itemStartTime c 0 φ i = some t.val then (1 : ℝ) else 0) := by
  unfold policySchedule
  rfl

/-- For a feasible policy `π`, `scheduleMarginal (policySchedule p c C π) i` equals the inclusion
probability `Pr_{Φ ~ p}[i ∈ π.selectedSet Φ]`. -/
lemma scheduleMarginal_policySchedule [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (c : I → Fin B → ℕ) (C : ℕ)
    {outerFamily : Set (Finset I)} {π : AdaptivePolicy I B}
    (hπ : IsFeasiblePolicy outerFamily c C π) (i : I) :
    scheduleMarginal (policySchedule p c C π) i =
      ∑ φ : I → Fin B, (prodPMF p φ).toReal *
        (if i ∈ π.selectedSet φ then (1 : ℝ) else 0) := by
  rw [scheduleMarginal_def]
  simp_rw [policySchedule_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  by_cases hi : i ∈ π.selectedSet φ
  · simp only [hi, ↓reduceIte]
    have hsome := (π.itemStartTime_isSome_iff c 0 φ (Finset.notMem_empty i)).mpr hi
    rcases Option.isSome_iff_exists.mp hsome with ⟨t0, ht0⟩
    have ht0_le : t0 ≤ C := by
      have hb := π.itemStartTime_add_maxItemCost_le c 0 φ (fun φ' _ ↦ by
        simpa using (isFeasiblePolicy_iff.mp hπ).1 φ') (Finset.notMem_empty i) ht0
      omega
    let tFin : Fin (C + 1) := ⟨t0, Nat.lt_succ_of_le ht0_le⟩
    rw [Finset.sum_eq_single_of_mem tFin (Finset.mem_univ tFin)]
    · simp [tFin, ht0]
    · intro t _ hne
      have hval : t0 ≠ t.val := fun h ↦ hne (Fin.ext h.symm)
      simp [ht0, hval]
  · simp only [hi, ↓reduceIte]
    have hnone : π.itemStartTime c 0 φ i = none := by
      rw [← Option.not_isSome_iff_eq_none,
        π.itemStartTime_isSome_iff c 0 φ (Finset.notMem_empty i)]
      exact hi
    simp [hnone]

/-- For a feasible policy `π`, `schedulePrefixSum (policySchedule p c C π) i T` equals
`Pr_{Φ ~ p}[∃ t ≤ T, startTime(π, Φ, i) = some t]`. -/
lemma schedulePrefixSum_policySchedule [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (c : I → Fin B → ℕ) (C : ℕ)
    {outerFamily : Set (Finset I)} {π : AdaptivePolicy I B}
    (hπ : IsFeasiblePolicy outerFamily c C π) (i : I) (T : ℕ) :
    schedulePrefixSum (policySchedule p c C π) i T =
      ∑ φ : I → Fin B, (prodPMF p φ).toReal *
        (if ∃ t ≤ T, π.itemStartTime c 0 φ i = some t then (1 : ℝ) else 0) := by
  rw [schedulePrefixSum_def]
  simp_rw [policySchedule_def]
  have hpush : ∀ t' : Fin (C + 1),
      (if t'.val ≤ T then ∑ φ : I → Fin B, (prodPMF p φ).toReal *
        (if π.itemStartTime c 0 φ i = some t'.val then (1 : ℝ) else 0) else 0) =
      ∑ φ : I → Fin B, (prodPMF p φ).toReal *
        (if t'.val ≤ T then
          (if π.itemStartTime c 0 φ i = some t'.val then (1 : ℝ) else 0) else 0) := by
    intro t'
    by_cases ht' : t'.val ≤ T <;> simp [ht']
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  rcases hst : π.itemStartTime c 0 φ i with _ | t0
  · simp
  · have ht0_le : t0 ≤ C := by
      have hb := π.itemStartTime_add_maxItemCost_le c 0 φ (fun φ' _ ↦ by
        simpa using (isFeasiblePolicy_iff.mp hπ).1 φ') (Finset.notMem_empty i) hst
      omega
    let tFin : Fin (C + 1) := ⟨t0, Nat.lt_succ_of_le ht0_le⟩
    rw [Finset.sum_eq_single_of_mem tFin (Finset.mem_univ tFin)]
    · by_cases hle : t0 ≤ T
      · simp [tFin, hle]
      · simp [tFin, hle]
    · intro t _ hne
      have hval : t0 ≠ t.val := fun h ↦ hne (Fin.ext h.symm)
      simp [hval]

private lemma pmf_sum_toReal_eq_one_cg {α : Type*} [Fintype α] (q : PMF α) :
    ∑ a : α, (q a).toReal = 1 := by
  have h := congrArg ENNReal.toReal (by simpa [tsum_fintype] using q.tsum_coe)
  rwa [ENNReal.toReal_sum (fun a _ ↦ q.apply_ne_top a), ENNReal.toReal_one] at h

/-- Every feasible deterministic adaptive policy `π` induces a `P1`-feasible schedule
`policySchedule p c C π`. -/
theorem policySchedule_isP1Feasible [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} (p : I → PMF (Fin B)) (c : I → Fin B → ℕ) (C : ℕ)
    {π : AdaptivePolicy I B} (hπ : IsFeasiblePolicy outerFamily c C π) :
    IsP1Feasible outerFamily p c C (policySchedule p c C π) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i t
    refine Finset.sum_nonneg fun φ _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    split_ifs <;> norm_num
  · intro i t ht
    rw [policySchedule_def]
    refine Finset.sum_eq_zero fun φ _ ↦ ?_
    have hne : π.itemStartTime c 0 φ i ≠ some t.val := by
      intro heq
      have hle := π.itemStartTime_add_maxItemCost_le c 0 φ (fun φ' _ ↦ by
        simpa using (isFeasiblePolicy_iff.mp hπ).1 φ') (Finset.notMem_empty i) heq
      omega
    simp [hne]
  · intro i
    rw [scheduleMarginal_policySchedule p c C hπ i]
    have hsum1 : (∑ φ : I → Fin B, (prodPMF p φ).toReal) = 1 :=
      pmf_sum_toReal_eq_one_cg (prodPMF p)
    have hle1 : (∑ φ : I → Fin B, (prodPMF p φ).toReal *
        (if i ∈ π.selectedSet φ then (1 : ℝ) else 0)) ≤
        ∑ φ : I → Fin B, (prodPMF p φ).toReal := by
      refine Finset.sum_le_sum fun φ _ ↦ ?_
      have h1 : (if i ∈ π.selectedSet φ then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg h1
    exact hle1.trans_eq hsum1
  · have hvec : scheduleMarginal (policySchedule p c C π) =
        ∑ φ : I → Fin B, (prodPMF p φ).toReal • setIndicatorVec (π.selectedSet φ) := by
      ext i
      rw [scheduleMarginal_policySchedule p c C hπ i, Finset.sum_apply]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      simp [setIndicatorVec_apply]
    refine mem_scaledOuterPolytope_iff.mpr
      ⟨scheduleMarginal (policySchedule p c C π), ?_, one_smul _ _⟩
    rw [hvec]
    exact finsetSum_smul_setIndicatorVec_mem_outerPolytope Finset.univ
      (fun φ ↦ (prodPMF p φ).toReal) (fun φ ↦ π.selectedSet φ)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (pmf_sum_toReal_eq_one_cg (prodPMF p))
      (fun φ _ ↦ (isFeasiblePolicy_iff.mp hπ).2 φ)
  · intro t
    have hindep : ∀ i : I, expectedTruncCost p c i t.val *
        schedulePrefixSum (policySchedule p c C π) i t.val =
        ∑ φ : I → Fin B, (prodPMF p φ).toReal *
          (if ∃ t' ≤ t.val, π.itemStartTime c 0 φ i = some t' then
            (min (c i (φ i)) t.val : ℝ) else 0) := by
      intro i
      rw [schedulePrefixSum_policySchedule p c C hπ i t.val]
      let E_i : (I → Fin B) → Prop := fun φ ↦ ∃ t' ≤ t.val, π.itemStartTime c 0 φ i = some t'
      have hE_upd : ∀ (φ : I → Fin B) (s : Fin B), E_i (Function.update φ i s) ↔ E_i φ := by
        intro φ s
        simp only [E_i, π.itemStartTime_update_self c 0 φ (Finset.notMem_empty i) s]
      let P : I → Fin B → ℝ := fun j s ↦ (p j s).toReal
      by_cases hB : Nonempty (Fin B)
      · obtain ⟨s₀⟩ := hB
        let P : I → Fin B → ℝ := fun j s ↦ (p j s).toReal
        have hLHS : (∑ φ : I → Fin B, (prodPMF p φ).toReal *
            (if E_i φ then (1 : ℝ) else 0)) =
            ∑ φo : OtherTypes (fun _ : I ↦ Fin B) i, otherTypeDist P i φo *
              (if E_i (extendProfile i s₀ φo) then (1 : ℝ) else 0) := by
          simp_rw [toReal_prodPMF_apply]
          change (∑ φ : I → Fin B, prodTypeDist P φ * (if E_i φ then (1 : ℝ) else 0)) = _
          rw [sum_typeProfile_eq_sum_otherTypes i, Finset.sum_comm]
          refine Finset.sum_congr rfl fun φo _ ↦ ?_
          have hterm : ∀ s : Fin B,
              prodTypeDist P (extendProfile i s φo) *
                (if E_i (extendProfile i s φo) then (1 : ℝ) else 0) =
              P i s * (otherTypeDist P i φo *
                (if E_i (extendProfile i s₀ φo) then (1 : ℝ) else 0)) := by
            intro s
            have hext : extendProfile i s φo = Function.update (extendProfile i s₀ φo) i s := by
              ext j; rcases eq_or_ne j i with rfl | hj <;> simp [*]
            rw [prodTypeDist_extendProfile, hext]
            simp only [hE_upd]
            ring
          simp_rw [hterm, ← Finset.sum_mul]
          rw [pmf_sum_toReal_eq_one_cg (p i), one_mul]
        have hRHS : (∑ φ : I → Fin B, (prodPMF p φ).toReal *
            (if E_i φ then (min (c i (φ i)) t.val : ℝ) else 0)) =
            expectedTruncCost p c i t.val *
              ∑ φo : OtherTypes (fun _ : I ↦ Fin B) i, otherTypeDist P i φo *
                (if E_i (extendProfile i s₀ φo) then (1 : ℝ) else 0) := by
          simp_rw [toReal_prodPMF_apply]
          change (∑ φ : I → Fin B, prodTypeDist P φ *
            (if E_i φ then (min (c i (φ i)) t.val : ℝ) else 0)) = _
          rw [sum_typeProfile_eq_sum_otherTypes i, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun φo _ ↦ ?_
          have hterm : ∀ s : Fin B,
              prodTypeDist P (extendProfile i s φo) *
                (if E_i (extendProfile i s φo) then
                  (min (c i (extendProfile i s φo i)) t.val : ℝ) else 0) =
              (P i s * (min (c i s) t.val : ℝ)) * (otherTypeDist P i φo *
                (if E_i (extendProfile i s₀ φo) then (1 : ℝ) else 0)) := by
            intro s
            have hext : extendProfile i s φo = Function.update (extendProfile i s₀ φo) i s := by
              ext j; rcases eq_or_ne j i with rfl | hj <;> simp [*]
            rw [prodTypeDist_extendProfile, hext]
            simp only [hE_upd, Function.update_self]
            split_ifs <;> ring
          simp_rw [hterm, ← Finset.sum_mul, expectedTruncCost_def]
          ring
        rw [hLHS, hRHS]
      · have hemp : IsEmpty (I → Fin B) := ⟨fun φ ↦ hB ⟨φ i⟩⟩
        simp
    simp_rw [hindep]
    rw [Finset.sum_comm]
    have hsum1 : (∑ φ : I → Fin B, (prodPMF p φ).toReal) = 1 :=
      pmf_sum_toReal_eq_one_cg (prodPMF p)
    have hbound_φ : ∀ φ : I → Fin B,
        (∑ i : I, if ∃ t' ≤ t.val, π.itemStartTime c 0 φ i = some t' then
          (min (c i (φ i)) t.val : ℝ) else 0) ≤ 2 * (t.val : ℝ) := by
      intro φ
      have hsub : (∑ i : I, if ∃ t' ≤ t.val, π.itemStartTime c 0 φ i = some t' then
          min (c i (φ i)) t.val else 0) =
          ∑ i ∈ π.selectedSet φ \ ∅,
            match π.itemStartTime c 0 φ i with
            | some t' => if t' ≤ t.val then min (c i (φ i)) t.val else 0
            | none => 0 := by
        rw [Finset.sdiff_empty, ← Finset.sum_subset (Finset.subset_univ (π.selectedSet φ))]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rcases hst : π.itemStartTime c 0 φ i with _ | t'
          · simp
          · by_cases hle : t' ≤ t.val
            · simp [hle]
            · simp [hle]
        · intro i _ hi
          have hnone : π.itemStartTime c 0 φ i = none := by
            rw [← Option.not_isSome_iff_eq_none,
              π.itemStartTime_isSome_iff c 0 φ (Finset.notMem_empty i)]
            exact hi
          simp [hnone]
      have hnat := π.sum_truncCost_le c 0 φ t.val
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, ← hsub] at hnat
      have hcast : ((∑ i : I, if ∃ t' ≤ t.val, π.itemStartTime c 0 φ i = some t' then
          min (c i (φ i)) t.val else 0 : ℕ) : ℝ) ≤ (2 * t.val : ℕ) :=
        Nat.cast_le.mpr hnat
      simpa using hcast
    calc ∑ φ : I → Fin B, ∑ i : I, (prodPMF p φ).toReal *
          (if ∃ t' ≤ t.val, π.itemStartTime c 0 φ i = some t' then
            (min (c i (φ i)) t.val : ℝ) else 0)
        = ∑ φ : I → Fin B, (prodPMF p φ).toReal *
            ∑ i : I, if ∃ t' ≤ t.val, π.itemStartTime c 0 φ i = some t' then
              (min (c i (φ i)) t.val : ℝ) else 0 :=
          Finset.sum_congr rfl fun φ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ φ : I → Fin B, (prodPMF p φ).toReal * (2 * (t.val : ℝ)) :=
          Finset.sum_le_sum fun φ _ ↦
            mul_le_mul_of_nonneg_left (hbound_φ φ) ENNReal.toReal_nonneg
      _ = 1 * (2 * (t.val : ℝ)) := by rw [← Finset.sum_mul, hsum1]

private lemma f_join_restrictRealization_sub_le [DecidableEq I]
    {f : (I → Fin (B + 1)) → ℝ} (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f)
    (v : I → Fin (B + 1)) (φ : I → Fin B) (S : Finset I) :
    f (v ⊔ restrictRealization φ S) - f v ≤
      ∑ i ∈ S, (f (v ⊔ unitExtVec i (φ i).succ) - f v) := by
  have hdr := isDRSubmodular_of_mono_isSubmodular hf_mono hf_sub
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have hjoin : v ⊔ restrictRealization φ (insert a S) =
        (v ⊔ restrictRealization φ S) ⊔ unitExtVec a (φ a).succ := by
      ext j
      rcases eq_or_ne j a with rfl | hja
      · simp [ha]
      · simp [restrictRealization_def, hja]
    have hstep : f ((v ⊔ restrictRealization φ S) ⊔ unitExtVec a (φ a).succ) -
        f (v ⊔ restrictRealization φ S) ≤
        f (v ⊔ unitExtVec a (φ a).succ) - f v :=
      (isDRSubmodular_iff.mp hdr) le_sup_left a (φ a).succ
    rw [hjoin]
    linarith

/-- Multilinear gradient inequality comparing any deterministic adaptive policy `π` against any
fractional vector `x ∈ [0, 1]^I`:
`f_avg(π) - F(x) ≤ ∑_{i ∈ I} Δ_i F(x) · x̄^*(i)`. -/
theorem expectedUtility_sub_multilinearExtension_le [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} (p : I → PMF (Fin B)) {f : (I → Fin (B + 1)) → ℝ}
    (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f)
    (c : I → Fin B → ℕ) (C : ℕ) {π : AdaptivePolicy I B}
    (hπ : IsFeasiblePolicy outerFamily c C π)
    (x : I → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    expectedUtility p f π - multilinearExtension (subsetExpectedUtility p f) x ≤
      ∑ i : I, multilinearMarginal (subsetExpectedUtility p f) x i *
        scheduleMarginal (policySchedule p c C π) i := by
  rw [multilinearExtension_eq_mixedStateExpectation p f x hx0 hx1,
    expectedUtility_def, mixedStateExpectation_def]
  have hsum_p : (∑ φ : I → Fin B, (prodPMF p φ).toReal) = 1 :=
    pmf_sum_toReal_eq_one_cg (prodPMF p)
  have hsum_h : (∑ v : I → Fin (B + 1), (mixedStatePMF p x hx0 hx1 v).toReal) = 1 :=
    pmf_sum_toReal_eq_one_cg (mixedStatePMF p x hx0 hx1)
  have hdiff : (∑ φ : I → Fin B, (prodPMF p φ).toReal *
      f (restrictRealization φ (π.selectedSet φ))) -
      (∑ v : I → Fin (B + 1), (mixedStatePMF p x hx0 hx1 v).toReal * f v) =
      ∑ φ : I → Fin B, ∑ v : I → Fin (B + 1),
        (prodPMF p φ).toReal * (mixedStatePMF p x hx0 hx1 v).toReal *
          (f (restrictRealization φ (π.selectedSet φ)) - f v) := by
    have h1 : (∑ φ : I → Fin B, (prodPMF p φ).toReal *
        f (restrictRealization φ (π.selectedSet φ))) =
        ∑ φ : I → Fin B, ∑ v : I → Fin (B + 1),
          (prodPMF p φ).toReal * (mixedStatePMF p x hx0 hx1 v).toReal *
            f (restrictRealization φ (π.selectedSet φ)) := by
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      have : (∑ v : I → Fin (B + 1), (prodPMF p φ).toReal *
          (mixedStatePMF p x hx0 hx1 v).toReal *
          f (restrictRealization φ (π.selectedSet φ))) =
          ((prodPMF p φ).toReal * (∑ v : I → Fin (B + 1),
            (mixedStatePMF p x hx0 hx1 v).toReal)) *
          f (restrictRealization φ (π.selectedSet φ)) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [this, hsum_h, mul_one]
    have h2 : (∑ v : I → Fin (B + 1), (mixedStatePMF p x hx0 hx1 v).toReal * f v) =
        ∑ φ : I → Fin B, ∑ v : I → Fin (B + 1),
          (prodPMF p φ).toReal * (mixedStatePMF p x hx0 hx1 v).toReal * f v := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have : (∑ φ : I → Fin B, (prodPMF p φ).toReal *
          (mixedStatePMF p x hx0 hx1 v).toReal * f v) =
          (∑ φ : I → Fin B, (prodPMF p φ).toReal) *
            (mixedStatePMF p x hx0 hx1 v).toReal * f v := by
        simp_rw [← Finset.sum_mul]
      rw [this, hsum_p, one_mul]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hdiff]
  have hterm_le : ∀ (φ : I → Fin B) (v : I → Fin (B + 1)),
      (prodPMF p φ).toReal * (mixedStatePMF p x hx0 hx1 v).toReal *
        (f (restrictRealization φ (π.selectedSet φ)) - f v) ≤
      ∑ i : I, (prodPMF p φ).toReal * (mixedStatePMF p x hx0 hx1 v).toReal *
        (if i ∈ π.selectedSet φ then f (v ⊔ unitExtVec i (φ i).succ) - f v else 0) := by
    intro φ v
    have hf1 : f (restrictRealization φ (π.selectedSet φ)) ≤
        f (v ⊔ restrictRealization φ (π.selectedSet φ)) := hf_mono le_sup_right
    have hf2 := f_join_restrictRealization_sub_le hf_mono hf_sub v φ (π.selectedSet φ)
    have hsum_i : (∑ i ∈ π.selectedSet φ, (f (v ⊔ unitExtVec i (φ i).succ) - f v)) =
        ∑ i : I, if i ∈ π.selectedSet φ then f (v ⊔ unitExtVec i (φ i).succ) - f v else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (π.selectedSet φ))]
      · refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]
      · intro i _ hi; simp [hi]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    linarith
  have hsum_le : (∑ φ : I → Fin B, ∑ v : I → Fin (B + 1),
      (prodPMF p φ).toReal * (mixedStatePMF p x hx0 hx1 v).toReal *
        (f (restrictRealization φ (π.selectedSet φ)) - f v)) ≤
      ∑ i : I, ∑ φ : I → Fin B, (prodPMF p φ).toReal *
        (if i ∈ π.selectedSet φ then
          mixedStateExpectation p x hx0 hx1 (fun v ↦ f (v ⊔ unitExtVec i (φ i).succ) - f v)
        else 0) := by
    calc ∑ φ : I → Fin B, ∑ v : I → Fin (B + 1),
          (prodPMF p φ).toReal * (mixedStatePMF p x hx0 hx1 v).toReal *
            (f (restrictRealization φ (π.selectedSet φ)) - f v)
        ≤ ∑ φ : I → Fin B, ∑ v : I → Fin (B + 1), ∑ i : I,
            (prodPMF p φ).toReal * (mixedStatePMF p x hx0 hx1 v).toReal *
              (if i ∈ π.selectedSet φ then f (v ⊔ unitExtVec i (φ i).succ) - f v else 0) :=
          Finset.sum_le_sum fun φ _ ↦ Finset.sum_le_sum fun v _ ↦ hterm_le φ v
      _ = ∑ i : I, ∑ φ : I → Fin B, (prodPMF p φ).toReal *
            (if i ∈ π.selectedSet φ then
              mixedStateExpectation p x hx0 hx1 (fun v ↦ f (v ⊔ unitExtVec i (φ i).succ) - f v)
            else 0) := by
          conv_lhs => enter [2, φ]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun φ _ ↦ ?_
          rw [mixedStateExpectation_def]
          by_cases hi : i ∈ π.selectedSet φ
          · simp [hi, Finset.mul_sum, mul_assoc]
          · simp [hi]
  refine hsum_le.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [scheduleMarginal_policySchedule p c C hπ i]
  by_cases hB : Nonempty (Fin B)
  · obtain ⟨s₀⟩ := hB
    let P : I → Fin B → ℝ := fun j s ↦ (p j s).toReal
    let g : Fin B → ℝ := fun s ↦
      mixedStateExpectation p x hx0 hx1 (fun v ↦ f (v ⊔ unitExtVec i s.succ) - f v)
    have hmem_upd : ∀ (φ : I → Fin B) (s : Fin B),
        i ∈ π.selectedSet (Function.update φ i s) ↔ i ∈ π.selectedSet φ :=
      fun φ s ↦ π.mem_selectedSet_update_self φ (Finset.notMem_empty i) s
    have hLHS : (∑ φ : I → Fin B, (prodPMF p φ).toReal *
        (if i ∈ π.selectedSet φ then g (φ i) else 0)) =
        (∑ s : Fin B, P i s * g s) *
          ∑ φo : OtherTypes (fun _ : I ↦ Fin B) i, otherTypeDist P i φo *
            (if i ∈ π.selectedSet (extendProfile i s₀ φo) then (1 : ℝ) else 0) := by
      simp_rw [toReal_prodPMF_apply]
      change (∑ φ : I → Fin B, prodTypeDist P φ * (if i ∈ π.selectedSet φ then g (φ i) else 0)) = _
      rw [sum_typeProfile_eq_sum_otherTypes i, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun φo _ ↦ ?_
      have hterm : ∀ s : Fin B,
          prodTypeDist P (extendProfile i s φo) *
            (if i ∈ π.selectedSet (extendProfile i s φo) then g (extendProfile i s φo i) else 0) =
          (P i s * g s) * (otherTypeDist P i φo *
            (if i ∈ π.selectedSet (extendProfile i s₀ φo) then (1 : ℝ) else 0)) := by
        intro s
        have hext : extendProfile i s φo = Function.update (extendProfile i s₀ φo) i s := by
          ext j; rcases eq_or_ne j i with rfl | hj <;> simp [*]
        rw [prodTypeDist_extendProfile, hext]
        simp only [hmem_upd, Function.update_self]
        split_ifs <;> ring
      simp_rw [hterm, ← Finset.sum_mul]
    have hRHS : (∑ φ : I → Fin B, (prodPMF p φ).toReal *
        (if i ∈ π.selectedSet φ then (1 : ℝ) else 0)) =
        ∑ φo : OtherTypes (fun _ : I ↦ Fin B) i, otherTypeDist P i φo *
          (if i ∈ π.selectedSet (extendProfile i s₀ φo) then (1 : ℝ) else 0) := by
      simp_rw [toReal_prodPMF_apply]
      change (∑ φ : I → Fin B, prodTypeDist P φ * (if i ∈ π.selectedSet φ then (1 : ℝ) else 0)) = _
      rw [sum_typeProfile_eq_sum_otherTypes i, Finset.sum_comm]
      refine Finset.sum_congr rfl fun φo _ ↦ ?_
      have hterm : ∀ s : Fin B,
          prodTypeDist P (extendProfile i s φo) *
            (if i ∈ π.selectedSet (extendProfile i s φo) then (1 : ℝ) else 0) =
          P i s * (otherTypeDist P i φo *
            (if i ∈ π.selectedSet (extendProfile i s₀ φo) then (1 : ℝ) else 0)) := by
        intro s
        have hext : extendProfile i s φo = Function.update (extendProfile i s₀ φo) i s := by
          ext j; rcases eq_or_ne j i with rfl | hj <;> simp [*]
        rw [prodTypeDist_extendProfile, hext]
        simp only [hmem_upd]
        ring
      simp_rw [hterm, ← Finset.sum_mul]
      rw [pmf_sum_toReal_eq_one_cg (p i), one_mul]
    have hexp : ∑ s : Fin B, P i s * g s =
        mixedStateExpectation p x hx0 hx1
          (fun v ↦ ∑ s : Fin B, (p i s).toReal * (f (v ⊔ unitExtVec i s.succ) - f v)) := by
      simp only [g, P, mixedStateExpectation_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    have hnonneg : 0 ≤ ∑ φo : OtherTypes (fun _ : I ↦ Fin B) i, otherTypeDist P i φo *
        (if i ∈ π.selectedSet (extendProfile i s₀ φo) then (1 : ℝ) else 0) := by
      refine Finset.sum_nonneg fun φo _ ↦ mul_nonneg
        (otherTypeDist_nonneg (fun j _ ↦ ENNReal.toReal_nonneg) i φo) ?_
      split_ifs <;> norm_num
    rw [hLHS, hRHS, hexp]
    exact mul_le_mul_of_nonneg_right
      (expect_join_unitExtVec_sub_le p hf_mono hf_sub x hx0 hx1 i) hnonneg
  · have hemp : IsEmpty (I → Fin B) := ⟨fun φ ↦ hB ⟨φ i⟩⟩
    simp

end PolicySchedule

/-! ### Continuous greedy algorithm (`\label{lem:kao}` and `\label{coro:kao}`) -/

section ContinuousGreedy

variable {I : Type*} {B C : ℕ}

/-- Compactness of the `P1`-feasible schedule set in `I → Fin (C + 1) → ℝ` when `outerFamily`
is nonempty and downward-closed. -/
lemma isCompact_isP1Feasible [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} (p : I → PMF (Fin B)) (c : I → Fin B → ℕ) (C : ℕ) :
    IsCompact {x : I → Fin (C + 1) → ℝ | IsP1Feasible outerFamily p c C x} := by
  let K : Set (I → Fin (C + 1) → ℝ) := {x | IsP1Feasible outerFamily p c C x}
  have hclosed : IsClosed K := by
    have h1 : IsClosed {x : I → Fin (C + 1) → ℝ | ∀ i t, 0 ≤ x i t} := by
      rw [show {x : I → Fin (C + 1) → ℝ | ∀ i t, 0 ≤ x i t} =
          ⋂ i : I, ⋂ t : Fin (C + 1), {x | 0 ≤ x i t} by ext; simp]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun t ↦
        isClosed_le continuous_const ((continuous_apply t).comp (continuous_apply i))
    have h2 : IsClosed {x : I → Fin (C + 1) → ℝ |
        ∀ i t, C < t.val + maxItemCost c i → x i t = 0} := by
      rw [show {x : I → Fin (C + 1) → ℝ | ∀ i t, C < t.val + maxItemCost c i → x i t = 0} =
          ⋂ i : I, ⋂ t : Fin (C + 1),
            {x | C < t.val + maxItemCost c i → x i t = 0} by ext; simp]
      refine isClosed_iInter fun i ↦ isClosed_iInter fun t ↦ ?_
      by_cases ht : C < t.val + maxItemCost c i
      · simpa [ht] using
          isClosed_eq ((continuous_apply t).comp (continuous_apply i)) continuous_const
      · simp [ht]
    have h3 : IsClosed {x : I → Fin (C + 1) → ℝ | ∀ i, scheduleMarginal x i ≤ 1} := by
      rw [show {x : I → Fin (C + 1) → ℝ | ∀ i, scheduleMarginal x i ≤ 1} =
          ⋂ i : I, {x | scheduleMarginal x i ≤ 1} by ext; simp]
      refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
      unfold scheduleMarginal
      fun_prop
    have h4 : IsClosed {x : I → Fin (C + 1) → ℝ |
        scheduleMarginal x ∈ scaledOuterPolytope outerFamily 1} := by
      have heq : scaledOuterPolytope outerFamily 1 = outerPolytope outerFamily := by
        ext v
        simp [mem_scaledOuterPolytope_iff]
      rw [heq, outerPolytope_def]
      have hcomp_poly : IsCompact (convexHull ℝ (setIndicatorVec '' outerFamily)) :=
        ((Set.toFinite outerFamily).image setIndicatorVec).isCompact_convexHull (𝕜 := ℝ)
      have hcont_marg : Continuous (scheduleMarginal (I := I) (C := C)) := by
        unfold scheduleMarginal
        fun_prop
      exact hcomp_poly.isClosed.preimage hcont_marg
    have h5 : IsClosed {x : I → Fin (C + 1) → ℝ | ∀ t : Fin (C + 1),
        ∑ i : I, expectedTruncCost p c i t.val * schedulePrefixSum x i t.val ≤
          1 * (2 * (t.val : ℝ))} := by
      rw [show {x : I → Fin (C + 1) → ℝ | ∀ t : Fin (C + 1),
          ∑ i : I, expectedTruncCost p c i t.val * schedulePrefixSum x i t.val ≤
            1 * (2 * (t.val : ℝ))} =
          ⋂ t : Fin (C + 1), {x | ∑ i : I, expectedTruncCost p c i t.val *
            schedulePrefixSum x i t.val ≤ 1 * (2 * (t.val : ℝ))} by ext; simp]
      refine isClosed_iInter fun t ↦ isClosed_le ?_ continuous_const
      have hrewrite : (fun x : I → Fin (C + 1) → ℝ ↦
          ∑ i : I, expectedTruncCost p c i t.val * schedulePrefixSum x i t.val) =
          fun x ↦ ∑ i : I, expectedTruncCost p c i t.val *
            ∑ t' ∈ Finset.univ.filter (fun t' : Fin (C + 1) ↦ t'.val ≤ t.val), x i t' := by
        ext x
        simp [schedulePrefixSum_def, Finset.sum_filter]
      rw [hrewrite]
      fun_prop
    have hK : K = {x | ∀ i t, 0 ≤ x i t} ∩
        ({x | ∀ i t, C < t.val + maxItemCost c i → x i t = 0} ∩
        ({x | ∀ i, scheduleMarginal x i ≤ 1} ∩
        ({x | scheduleMarginal x ∈ scaledOuterPolytope outerFamily 1} ∩
        {x | ∀ t : Fin (C + 1),
          ∑ i : I, expectedTruncCost p c i t.val * schedulePrefixSum x i t.val ≤
            1 * (2 * (t.val : ℝ))}))) := by
      ext x
      simp [K, isP1Feasible_def, isScaledP1Feasible_def]
    rw [hK]
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hsub : K ⊆ Set.Icc (0 : I → Fin (C + 1) → ℝ) 1 := by
    intro x hx
    refine ⟨fun i t ↦ hx.1 i t, fun i t ↦ ?_⟩
    have hle : x i t ≤ scheduleMarginal x i :=
      Finset.single_le_sum (fun t' _ ↦ hx.1 i t') (Finset.mem_univ t)
    exact hle.trans (hx.2.2.1 i)
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

/-- Existence of a `P1`-feasible schedule maximizing any linear objective `∑ i, w i * x̄(i)`. -/
lemma exists_p1_linear_max [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} (hempty : ∅ ∈ outerFamily)
    (p : I → PMF (Fin B)) (c : I → Fin B → ℕ) (C : ℕ) (w : I → ℝ) :
    ∃ z : I → Fin (C + 1) → ℝ, IsP1Feasible outerFamily p c C z ∧
      ∀ x : I → Fin (C + 1) → ℝ, IsP1Feasible outerFamily p c C x →
        ∑ i : I, w i * scheduleMarginal x i ≤ ∑ i : I, w i * scheduleMarginal z i := by
  let K : Set (I → Fin (C + 1) → ℝ) := {x | IsP1Feasible outerFamily p c C x}
  have hne : K.Nonempty := ⟨0, isP1Feasible_zero hempty p c C⟩
  have hcomp : IsCompact K := isCompact_isP1Feasible p c C
  have hcont : Continuous (fun x : I → Fin (C + 1) → ℝ ↦
      ∑ i : I, w i * scheduleMarginal x i) := by
    unfold scheduleMarginal
    fun_prop
  obtain ⟨z, hzK, hzmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  exact ⟨z, hzK, fun x hx ↦ hzmax hx⟩

/-- Chosen `P1`-feasible greedy direction `z` at current schedule `x` maximizing the multilinear
gradient inner product `∑ i, Δ_i F(x̄) · z̄(i)`. -/
noncomputable def continuousGreedyDirection [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} (hempty : ∅ ∈ outerFamily)
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (c : I → Fin B → ℕ) (C : ℕ)
    (x : I → Fin (C + 1) → ℝ) : I → Fin (C + 1) → ℝ :=
  Classical.choose (exists_p1_linear_max hempty p c C
    (multilinearMarginal (subsetExpectedUtility p f) (scheduleMarginal x)))

lemma continuousGreedyDirection_isP1Feasible [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} (hempty : ∅ ∈ outerFamily)
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (c : I → Fin B → ℕ) (C : ℕ)
    (x : I → Fin (C + 1) → ℝ) :
    IsP1Feasible outerFamily p c C (continuousGreedyDirection hempty p f c C x) :=
  (Classical.choose_spec (exists_p1_linear_max hempty p c C
    (multilinearMarginal (subsetExpectedUtility p f) (scheduleMarginal x)))).1

lemma continuousGreedyDirection_max [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} (hempty : ∅ ∈ outerFamily)
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (c : I → Fin B → ℕ) (C : ℕ)
    (x z : I → Fin (C + 1) → ℝ) (hz : IsP1Feasible outerFamily p c C z) :
    ∑ i : I, multilinearMarginal (subsetExpectedUtility p f) (scheduleMarginal x) i *
        scheduleMarginal z i ≤
      ∑ i : I, multilinearMarginal (subsetExpectedUtility p f) (scheduleMarginal x) i *
        scheduleMarginal (continuousGreedyDirection hempty p f c C x) i :=
  (Classical.choose_spec (exists_p1_linear_max hempty p c C
    (multilinearMarginal (subsetExpectedUtility p f) (scheduleMarginal x)))).2 z hz

/-- `k`-th iterate of the continuous greedy algorithm with step size `δ`. -/
noncomputable def continuousGreedyIterate [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} (hempty : ∅ ∈ outerFamily)
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (c : I → Fin B → ℕ) (C : ℕ)
    (δ : ℝ) : ℕ → I → Fin (C + 1) → ℝ
  | 0 => 0
  | k + 1 =>
    let xk := continuousGreedyIterate hempty p f c C δ k
    xk + δ • continuousGreedyDirection hempty p f c C xk

/-- For `0 ≤ δ`, the `k`-th continuous greedy iterate is `(k * δ)`-scaled `P1`-feasible. -/
lemma continuousGreedyIterate_isScaledP1Feasible [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} (hempty : ∅ ∈ outerFamily)
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (c : I → Fin B → ℕ) (C : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    IsScaledP1Feasible outerFamily p c C ((k : ℝ) * δ)
      (continuousGreedyIterate hempty p f c C δ k) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, continuousGreedyIterate]
    exact isScaledP1Feasible_zero hempty p c C
  | succ k ih =>
    let xk := continuousGreedyIterate hempty p f c C δ k
    have hstep := isScaledP1Feasible_add_smul
      (mul_nonneg (Nat.cast_nonneg k) hδ) hδ ih
      (continuousGreedyDirection_isP1Feasible hempty p f c C xk)
    have hcast : ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ := by
      push_cast
      ring
    rwa [hcast, continuousGreedyIterate]

private lemma subsetExpectedUtility_mono [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) {f : (I → Fin (B + 1)) → ℝ} (hf_mono : Monotone f) :
    Monotone (subsetExpectedUtility p f) := by
  intro S T hST
  rw [subsetExpectedUtility_def, subsetExpectedUtility_def]
  refine Finset.sum_le_sum fun φ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact hf_mono (restrictRealization_mono φ hST)

private lemma continuousGreedyIterate_bound [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} (hOuter : IsLowerSet outerFamily)
    (hOuterNE : outerFamily.Nonempty)
    (p : I → PMF (Fin B)) {f : (I → Fin (B + 1)) → ℝ}
    (hf_nonneg : ∀ u, 0 ≤ f u) (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f)
    (c : I → Fin B → ℕ) (C : ℕ) {N : ℕ} (hN : 0 < N)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (k : ℕ) (hk : k ≤ N) :
    let hempty : ∅ ∈ outerFamily := by
      obtain ⟨S₀, hS₀⟩ := hOuterNE
      exact hOuter (Finset.empty_subset S₀) hS₀
    let δ : ℝ := l / (N : ℝ)
    let M : ℝ := 2 * (Fintype.card I : ℝ) ^ 2 *
      (subsetExpectedUtility p f Finset.univ - subsetExpectedUtility p f ∅)
    let opt := optPolicyValue p f outerFamily c C
    opt - multilinearExtension (subsetExpectedUtility p f)
        (scheduleMarginal (continuousGreedyIterate hempty p f c C δ k)) ≤
      (1 - δ) ^ k * opt + (k : ℝ) * M * δ ^ 2 := by
  intro hempty δ M opt
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ0 : 0 ≤ δ := div_nonneg hl0 hN_pos.le
  have hδ_le_one : δ ≤ 1 := (div_le_one hN_pos).mpr (hl1.trans (by exact_mod_cast hN))
  obtain ⟨π_opt, hπ_opt, hπ_opt_val, _⟩ :=
    exists_optimal_policy p f hOuter hOuterNE c C
  have hfbar_mono : Monotone (subsetExpectedUtility p f) := subsetExpectedUtility_mono p hf_mono
  induction k with
  | zero =>
    have hF0 : 0 ≤ multilinearExtension (subsetExpectedUtility p f)
        (scheduleMarginal (continuousGreedyIterate hempty p f c C δ 0)) := by
      have hmarg0 : scheduleMarginal (continuousGreedyIterate hempty p f c C δ 0) = 0 := by
        ext i; simp [continuousGreedyIterate, scheduleMarginal_def]
      rw [hmarg0, multilinearExtension_zero, subsetExpectedUtility_def]
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf_nonneg _)
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ k ih =>
    have hk_le : k ≤ N := Nat.le_of_succ_le hk
    have ih' := ih hk_le
    let xk := continuousGreedyIterate hempty p f c C δ k
    let zk := continuousGreedyDirection hempty p f c C xk
    have hxk_feas := continuousGreedyIterate_isScaledP1Feasible hempty p f c C hδ0 k
    have hzk_feas := continuousGreedyDirection_isP1Feasible hempty p f c C xk
    have hxk_marg0 : ∀ i, 0 ≤ scheduleMarginal xk i :=
      fun i ↦ scheduleMarginal_nonneg hxk_feas.1 i
    have hxk_marg1 : ∀ i, scheduleMarginal xk i ≤ 1 := by
      intro i
      have hkd : (k : ℝ) * δ ≤ 1 := by
        calc (k : ℝ) * (l / (N : ℝ)) ≤ (N : ℝ) * (1 / (N : ℝ)) :=
              mul_le_mul (Nat.cast_le.mpr hk_le)
                (div_le_div_of_nonneg_right hl1 hN_pos.le) hδ0 (Nat.cast_nonneg N)
          _ = 1 := mul_one_div_cancel hN_pos.ne'
      exact (hxk_feas.2.2.1 i).trans hkd
    have hzk_marg0 : ∀ i, 0 ≤ scheduleMarginal zk i :=
      fun i ↦ scheduleMarginal_nonneg hzk_feas.1 i
    have hzk_marg1 : ∀ i, scheduleMarginal zk i ≤ 1 := hzk_feas.2.2.1
    have hsum_step : ∀ i, scheduleMarginal (xk + δ • zk) i ≤ 1 := by
      intro i
      rw [scheduleMarginal_add, scheduleMarginal_smul]
      have hkd : ((k + 1 : ℕ) : ℝ) * δ ≤ 1 := by
        calc ((k + 1 : ℕ) : ℝ) * (l / (N : ℝ)) ≤ (N : ℝ) * (1 / (N : ℝ)) :=
              mul_le_mul (Nat.cast_le.mpr hk)
                (div_le_div_of_nonneg_right hl1 hN_pos.le) hδ0 (Nat.cast_nonneg N)
          _ = 1 := mul_one_div_cancel hN_pos.ne'
      have hadd := add_le_add (hxk_feas.2.2.1 i) (mul_le_mul_of_nonneg_left (hzk_marg1 i) hδ0)
      have hcast : ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ := by push_cast; ring
      linarith
    have hmarg_step : scheduleMarginal (xk + δ • zk) =
        scheduleMarginal xk + δ • scheduleMarginal zk := by
      ext i; simp [scheduleMarginal_add, scheduleMarginal_smul]
    have hstep := multilinearExtension_step_lower_bound hfbar_mono
      (fun i ↦ ⟨hxk_marg0 i, hxk_marg1 i⟩) hzk_marg0 hzk_marg1 hδ0 (fun i ↦ by
        simpa [scheduleMarginal_add, scheduleMarginal_smul] using hsum_step i)
    rw [← hmarg_step] at hstep
    simp_rw [mul_comm (scheduleMarginal zk _)] at hstep
    have hgrad1 := expectedUtility_sub_multilinearExtension_le p hf_mono hf_sub c C hπ_opt
      (scheduleMarginal xk) hxk_marg0 hxk_marg1
    have hgrad2 := continuousGreedyDirection_max hempty p f c C xk
      (policySchedule p c C π_opt) (policySchedule_isP1Feasible p c C hπ_opt)
    have hsum_z : ∑ i : I, scheduleMarginal zk i ≤ (Fintype.card I : ℝ) := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset I)) ↦ hzk_marg1 i
    have herr_le : 2 * (Fintype.card I : ℝ) * (∑ i : I, scheduleMarginal zk i) *
        (subsetExpectedUtility p f Finset.univ - subsetExpectedUtility p f ∅) * δ ^ 2 ≤
        M * δ ^ 2 := by
      have hfdiff_nn : 0 ≤ subsetExpectedUtility p f Finset.univ - subsetExpectedUtility p f ∅ :=
        sub_nonneg.mpr (hfbar_mono (Finset.empty_subset _))
      have h1 : 2 * (Fintype.card I : ℝ) * (∑ i : I, scheduleMarginal zk i) ≤
          2 * (Fintype.card I : ℝ) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
      have h2 := mul_le_mul_of_nonneg_right h1 hfdiff_nn
      have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg δ)
      simpa [M, mul_assoc] using h3
    have hstep_comb : multilinearExtension (subsetExpectedUtility p f)
        (scheduleMarginal (xk + δ • zk)) -
        multilinearExtension (subsetExpectedUtility p f) (scheduleMarginal xk) ≥
        δ * (opt - multilinearExtension (subsetExpectedUtility p f) (scheduleMarginal xk)) -
          M * δ ^ 2 := by
      have hgd : δ * (opt - multilinearExtension (subsetExpectedUtility p f)
          (scheduleMarginal xk)) ≤
          δ * ∑ i : I, multilinearMarginal (subsetExpectedUtility p f) (scheduleMarginal xk) i *
            scheduleMarginal zk i :=
        mul_le_mul_of_nonneg_left (by linarith [hπ_opt_val, hgrad1, hgrad2]) hδ0
      linarith
    have hnext : opt - multilinearExtension (subsetExpectedUtility p f)
        (scheduleMarginal (xk + δ • zk)) ≤
        (1 - δ) * (opt - multilinearExtension (subsetExpectedUtility p f)
          (scheduleMarginal xk)) + M * δ ^ 2 := by linarith
    have hmul_ih := mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hδ_le_one)
    have hM_nn : 0 ≤ M * δ ^ 2 := by
      have hfdiff_nn : 0 ≤ subsetExpectedUtility p f Finset.univ - subsetExpectedUtility p f ∅ :=
        sub_nonneg.mpr (hfbar_mono (Finset.empty_subset _))
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hfdiff_nn)
        (sq_nonneg δ)
    have hpow : (1 - δ) * ((1 - δ) ^ k * opt + (k : ℝ) * M * δ ^ 2) + M * δ ^ 2 ≤
        (1 - δ) ^ (k + 1) * opt + ((k + 1 : ℕ) : ℝ) * M * δ ^ 2 := by
      have h1 : (1 - δ) * ((k : ℝ) * M * δ ^ 2) ≤ (k : ℝ) * M * δ ^ 2 := by
        have hkM_nn : 0 ≤ (k : ℝ) * M * δ ^ 2 := by
          simpa [mul_assoc] using mul_nonneg (Nat.cast_nonneg k) hM_nn
        exact mul_le_of_le_one_left hkM_nn (sub_le_self 1 hδ0)
      have h2 : (1 - δ) * ((1 - δ) ^ k * opt) = (1 - δ) ^ (k + 1) * opt := by
        rw [pow_succ']; ring
      push_cast
      linarith
    change opt - multilinearExtension (subsetExpectedUtility p f)
        (scheduleMarginal (xk + δ • zk)) ≤
      (1 - δ) ^ (k + 1) * opt + ((k + 1 : ℕ) : ℝ) * M * δ ^ 2
    linarith

/-- **Lemma 1**: For any stopping time `l ∈ [0, 1]` and any error tolerance
`ε > 0` (capturing step size `δ = l / N = o(n⁻³)` for `N` sufficiently large), the continuous
greedy algorithm outputs a schedule `x` satisfying `IsScaledP1Feasible outerFamily p c C l x`
and `F(x̄) ≥ (1 - e^{-l} - ε) f_avg(π^{opt})`. -/
theorem continuousGreedy_exists_approx [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} (hOuter : IsLowerSet outerFamily)
    (hOuterNE : outerFamily.Nonempty)
    (p : I → PMF (Fin B)) {f : (I → Fin (B + 1)) → ℝ}
    (hf_nonneg : ∀ u, 0 ≤ f u) (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f)
    (c : I → Fin B → ℕ) (C : ℕ) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : I → Fin (C + 1) → ℝ,
      IsScaledP1Feasible outerFamily p c C l x ∧
      (1 - Real.exp (-l) - ε) * optPolicyValue p f outerFamily c C ≤
        multilinearExtension (subsetExpectedUtility p f) (scheduleMarginal x) := by
  rcases hOuterNE with ⟨S₀, hS₀⟩
  have hempty : ∅ ∈ outerFamily := hOuter (Finset.empty_subset S₀) hS₀
  let opt := optPolicyValue p f outerFamily c C
  have hopt_nn : 0 ≤ opt := optPolicyValue_nonneg p hf_nonneg hOuter ⟨S₀, hS₀⟩ c C
  let M : ℝ := 2 * (Fintype.card I : ℝ) ^ 2 *
    (subsetExpectedUtility p f Finset.univ - subsetExpectedUtility p f ∅)
  have hM_nn : 0 ≤ M :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (sub_nonneg.mpr (subsetExpectedUtility_mono p hf_mono (Finset.empty_subset _)))
  by_cases hopt0 : opt = 0
  · refine ⟨0, ?_, ?_⟩
    · refine ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl,
        fun _ ↦ by simp [scheduleMarginal_def, hl0], ?_, ?_⟩
      · refine mem_scaledOuterPolytope_iff.mpr ⟨0, zero_mem_outerPolytope hempty, ?_⟩
        ext i; simp [scheduleMarginal_def]
      · intro t
        simp only [schedulePrefixSum_def, Pi.zero_apply, ite_self, mul_zero, Finset.sum_const_zero]
        exact mul_nonneg hl0 (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    · rw [show optPolicyValue p f outerFamily c C = 0 from hopt0, mul_zero]
      have hmarg0 : scheduleMarginal (0 : I → Fin (C + 1) → ℝ) = 0 := by
        ext i; simp [scheduleMarginal_def]
      rw [hmarg0, multilinearExtension_zero, subsetExpectedUtility_def]
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf_nonneg _)
  · have hopt_pos : 0 < opt := lt_of_le_of_ne hopt_nn (Ne.symm hopt0)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (M * l ^ 2 / (ε * opt))
    let N : ℕ := max N₀ 1
    have hN_pos_nat : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right N₀ 1)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
    let δ : ℝ := l / (N : ℝ)
    let x := continuousGreedyIterate hempty p f c C δ N
    refine ⟨x, ?_, ?_⟩
    · have hfeas := continuousGreedyIterate_isScaledP1Feasible hempty p f c C
        (div_nonneg hl0 hN_pos.le) N
      have hNl : (N : ℝ) * δ = l := mul_div_cancel₀ l hN_pos.ne'
      rwa [hNl] at hfeas
    · have hb := continuousGreedyIterate_bound hOuter ⟨S₀, hS₀⟩ p hf_nonneg hf_mono hf_sub
        c C hN_pos_nat hl0 hl1 N le_rfl
      dsimp only at hb
      have hδ_le_one : δ ≤ 1 := (div_le_one hN_pos).mpr (hl1.trans (by exact_mod_cast hN_pos_nat))
      have hexp1 : 1 - δ ≤ Real.exp (-δ) := by
        linarith [Real.add_one_le_exp (-δ)]
      have hexpN : (1 - δ) ^ N ≤ Real.exp (-l) := by
        calc (1 - δ) ^ N ≤ (Real.exp (-δ)) ^ N :=
              pow_le_pow_left₀ (sub_nonneg.mpr hδ_le_one) hexp1 N
          _ = Real.exp ((N : ℝ) * (-δ)) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (-l) := by
              congr 1
              have : (N : ℝ) * δ = l := mul_div_cancel₀ l hN_pos.ne'
              linarith
      have herr_lt : M * l ^ 2 / (N : ℝ) ≤ ε * opt := by
        have hN_gt : M * l ^ 2 / (ε * opt) < (N : ℝ) :=
          lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_max_left N₀ 1))
        have h1 : M * l ^ 2 ≤ (N : ℝ) * (ε * opt) :=
          (div_lt_iff₀ (mul_pos hε hopt_pos)).mp hN_gt |>.le
        exact (div_le_iff₀ hN_pos).mpr (by linarith)
      have herr_eq : (N : ℝ) * M * δ ^ 2 = M * l ^ 2 / (N : ℝ) := by
        dsimp only [δ]
        field_simp [hN_pos.ne']
      rw [herr_eq] at hb
      have hpow_opt : (1 - δ) ^ N * opt ≤ Real.exp (-l) * opt :=
        mul_le_mul_of_nonneg_right hexpN hopt_nn
      linarith

/-- **Corollary 1**: Specializing Lemma 1 to stopping time
`l = min β (1 / 4)` for `0 ≤ β` yields a schedule `y` satisfying
`IsScaledP1Feasible outerFamily p c C (min β (1 / 4)) y` and
`F(ȳ) ≥ (1 - e^{-min{β, 1/4}} - ε) f_avg(π^{opt})`. -/
theorem continuousGreedy_min_beta_quarter [Fintype I] [DecidableEq I]
    {outerFamily : Set (Finset I)} (hOuter : IsLowerSet outerFamily)
    (hOuterNE : outerFamily.Nonempty)
    (p : I → PMF (Fin B)) {f : (I → Fin (B + 1)) → ℝ}
    (hf_nonneg : ∀ u, 0 ≤ f u) (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f)
    (c : I → Fin B → ℕ) (C : ℕ) {β : ℝ} (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : I → Fin (C + 1) → ℝ,
      IsScaledP1Feasible outerFamily p c C (min β (1 / 4)) y ∧
      (1 - Real.exp (-min β (1 / 4)) - ε) * optPolicyValue p f outerFamily c C ≤
        multilinearExtension (subsetExpectedUtility p f) (scheduleMarginal y) :=
  continuousGreedy_exists_approx hOuter hOuterNE p hf_nonneg hf_mono hf_sub c C
    (le_min hβ (by norm_num)) ((min_le_right β (1 / 4)).trans (by norm_num)) hε

end ContinuousGreedy

end Papers.arxiv_2111_06037
