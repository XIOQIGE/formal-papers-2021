module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Vujanic, Andrew Hill,
   "Computationally Efficient Dynamic Traffic Optimization Of Railway Systems",
   arXiv:2105.03924, https://arxiv.org/abs/2105.03924. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03924.SafeStates

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Schedule Concatenation and Edge Extension Lemmas

Definition of schedule concatenation `extendSchedule` together with prefix-usage predicates,
departure/arrival upper bounds (`y_le_arr_of_isFeasible`), and edge/slot transition lemmas
supporting `isFeasibleSchedule_extendSchedule` in Vujanic–Hill,
*Computationally Efficient Dynamic Traffic Optimization Of Railway Systems* (`arXiv:2105.03924`).

## Main declarations

- `Papers.arxiv_2105_03924.y_le_arr_of_isFeasible`: explicit uniform arrival-time bound `T` for
  any feasible schedule on a finite train fleet.
- `Papers.arxiv_2105_03924.prefixUsesEdge`, `Papers.arxiv_2105_03924.prefixUsesNode`: prefix
  edge/node traversal predicates over `[0, f₁)`.
- `Papers.arxiv_2105_03924.extendSchedule`: explicit concatenation of a prefix schedule `sol₁`
  with a tail schedule `sol₂` delayed by `shift`.
- `Papers.arxiv_2105_03924.extendSchedule_hedge`: Big-`M`-free edge conflict preservation for
  `extendSchedule`.

## Source correspondence

- `main.tex`, Section 4.1 (``):
  Remark 1 (``).
-/

@[expose] public section

namespace Papers.arxiv_2105_03924

section Helpers

/-- Uniform arrival-time bound `T ≥ 0` over all active stages of a feasible schedule `sol`. -/
lemma y_le_arr_of_isFeasible {I N E : Type*} [Finite I] [LT I]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net}
    {x : SystemState I} (hx : IsValidState paths x)
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E}
    (hsol : IsFeasibleSchedule paths x f M sol) :
    ∃ T : ℝ, 0 ≤ T ∧
      ∀ i k (hk : k < f i),
        have hk' : x.posIdx i + k < paths.len i := by
          have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
        sol.y i k + stageTravelTime paths x i k hk' ≤ T := by
  classical
  let _instF : Fintype I := Fintype.ofFinite I
  let termMax : I → ℝ := fun i ↦
    if h : 0 < f i then
      have hlt : x.posIdx i + (f i - 1) < paths.len i := by
        have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
      sol.y i (f i - 1) + stageTravelTime paths x i (f i - 1) hlt
    else 0
  let T : ℝ := ∑ i : I, max 0 (termMax i)
  refine ⟨T, Finset.sum_nonneg (fun i _ ↦ le_max_left _ _), fun i k hk ↦ ?_⟩
  have hk_pos : 0 < f i := lt_of_le_of_lt (Nat.zero_le k) hk
  have hmono : ∀ a b, a ≤ b → b < f i → sol.y i a ≤ sol.y i b := by
    intro a b hab hb
    have hdiff : ∀ d, a + d < f i → sol.y i a ≤ sol.y i (a + d) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro had1
        have had : a + d < f i := by omega
        have had' : x.posIdx i + (a + d) < paths.len i := by
          have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
        have hseq : sol.y i (a + d) + stageTravelTime paths x i (a + d) had' ≤
            sol.y i (a + (d + 1)) := by
          simpa only [Nat.add_assoc] using hsol.sequentiality i (a + d) had1
        have hpos := stageTravelTime_pos hx had'
        have ih' := ih had
        linarith
    have hd := hdiff (b - a) (by omega)
    have heq : a + (b - a) = b := by omega
    rwa [heq] at hd
  have hlast_lt : x.posIdx i + (f i - 1) < paths.len i := by
    have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
  have hterm : termMax i =
      sol.y i (f i - 1) + stageTravelTime paths x i (f i - 1) hlast_lt := by
    simp only [termMax, hk_pos, ↓reduceDIte]
  have hsingle : max 0 (termMax i) ≤ T :=
    Finset.single_le_sum (fun j _ ↦ le_max_left 0 (termMax j)) (Finset.mem_univ i)
  have hmem : termMax i ≤ T := le_trans (le_max_right _ _) hsingle
  have hk_le : k ≤ f i - 1 := by omega
  rcases eq_or_lt_of_le hk_le with hkeq | hklt
  · subst hkeq
    linarith
  · have hk1_lt : k + 1 < f i := by omega
    have hk' : x.posIdx i + k < paths.len i := by
      have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
    have hseq : sol.y i k + stageTravelTime paths x i k hk' ≤ sol.y i (k + 1) :=
      hsol.sequentiality i k hk1_lt
    have hm := hmono (k + 1) (f i - 1) (by omega) (by omega)
    have hpos := stageTravelTime_pos hx hlast_lt
    linarith

/-- Whether train `i` traverses edge `e` strictly within the prefix `[0, f₁ i)`. -/
def prefixUsesEdge {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (f₁ : I → ℕ)
    (i : I) (e : E) : Prop :=
  ∃ k < f₁ i, ∃ hk : x.posIdx i + k < paths.len i, paths.edgeAt i (x.posIdx i + k) hk = e

/-- Whether train `i` visits node `n` within the prefix `[0, f₁ i]`. -/
def prefixUsesNode {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (f₁ : I → ℕ)
    (i : I) (n : N) : Prop :=
  ∃ k ≤ f₁ i, paths.nodeAt i (x.posIdx i + k) = n

lemma prefixUsesEdge_iff {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (f₁ : I → ℕ)
    (i : I) (e : E) :
    prefixUsesEdge paths x f₁ i e ↔
      ∃ k < f₁ i, ∃ hk : x.posIdx i + k < paths.len i, paths.edgeAt i (x.posIdx i + k) hk = e :=
  Iff.rfl

lemma prefixUsesNode_iff {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (f₁ : I → ℕ)
    (i : I) (n : N) :
    prefixUsesNode paths x f₁ i n ↔ ∃ k ≤ f₁ i, paths.nodeAt i (x.posIdx i + k) = n :=
  Iff.rfl

end Helpers

/-! ### Schedule Concatenation and Extension -/

/-- Concatenate a feasible prefix schedule `sol₁` on `\mathcal{P}(x, f₁)` with a tail schedule
`sol₂` on `\mathcal{P}(terminalStateOfSchedule paths x f₁ sol₁, f₂)` delayed by `shift`.
Departure times on `k < f₁ i` agree verbatim with `sol₁.y i k`, and binary decisions on nodes/edges
visited in `[0, f₁ i]` agree with `sol₁`. -/
noncomputable def extendSchedule {I N E : Type*}
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
    (x : SystemState I) (f₁ : I → ℕ)
    (sol₁ sol₂ : Schedule I N E) (shift : ℝ) : Schedule I N E where
  y i k := if k < f₁ i then sol₁.y i k else shift + sol₂.y i (k - f₁ i)
  zEdge i j e := by
    classical
    exact if prefixUsesEdge paths x f₁ i e then
      if prefixUsesEdge paths x f₁ j e then sol₁.zEdge i j e else true
    else
      if prefixUsesEdge paths x f₁ j e then false else sol₂.zEdge i j e
  zNode i j n := by
    classical
    exact if prefixUsesNode paths x f₁ i n then
      if prefixUsesNode paths x f₁ j n then sol₁.zNode i j n else true
    else
      if prefixUsesNode paths x f₁ j n then false else sol₂.zNode i j n
  zSlot i n l := by
    classical
    exact if prefixUsesNode paths x f₁ i n then sol₁.zSlot i n l else sol₂.zSlot i n l

section ExtendAPI

variable {I N E : Type*} {net : RailwayNetwork N E} (paths : TrainPaths I N E net)
  (x : SystemState I) (f₁ : I → ℕ) (sol₁ sol₂ : Schedule I N E) (shift : ℝ)

@[simp]
lemma extendSchedule_y_lt {i : I} {k : ℕ} (hk : k < f₁ i) :
    (extendSchedule paths x f₁ sol₁ sol₂ shift).y i k = sol₁.y i k := by
  simp [extendSchedule, hk]

@[simp]
lemma extendSchedule_y_ge {i : I} {k : ℕ} (hk : f₁ i ≤ k) :
    (extendSchedule paths x f₁ sol₁ sol₂ shift).y i k = shift + sol₂.y i (k - f₁ i) := by
  have hn : ¬ k < f₁ i := Nat.not_lt.mpr hk
  simp [extendSchedule, hn]

lemma extendSchedule_zEdge_both_prefix {i j : I} {e : E}
    (hi : prefixUsesEdge paths x f₁ i e) (hj : prefixUsesEdge paths x f₁ j e) :
    (extendSchedule paths x f₁ sol₁ sol₂ shift).zEdge i j e = sol₁.zEdge i j e := by
  classical
  simp [extendSchedule, hi, hj]

lemma extendSchedule_zEdge_left_prefix {i j : I} {e : E}
    (hi : prefixUsesEdge paths x f₁ i e) (hj : ¬ prefixUsesEdge paths x f₁ j e) :
    (extendSchedule paths x f₁ sol₁ sol₂ shift).zEdge i j e = true := by
  classical
  simp [extendSchedule, hi, hj]

lemma extendSchedule_zEdge_right_prefix {i j : I} {e : E}
    (hi : ¬ prefixUsesEdge paths x f₁ i e) (hj : prefixUsesEdge paths x f₁ j e) :
    (extendSchedule paths x f₁ sol₁ sol₂ shift).zEdge i j e = false := by
  classical
  simp [extendSchedule, hi, hj]

lemma extendSchedule_zEdge_neither_prefix {i j : I} {e : E}
    (hi : ¬ prefixUsesEdge paths x f₁ i e) (hj : ¬ prefixUsesEdge paths x f₁ j e) :
    (extendSchedule paths x f₁ sol₁ sol₂ shift).zEdge i j e = sol₂.zEdge i j e := by
  classical
  simp [extendSchedule, hi, hj]

lemma extendSchedule_zNode_both_prefix {i j : I} {n : N}
    (hi : prefixUsesNode paths x f₁ i n) (hj : prefixUsesNode paths x f₁ j n) :
    (extendSchedule paths x f₁ sol₁ sol₂ shift).zNode i j n = sol₁.zNode i j n := by
  classical
  simp [extendSchedule, hi, hj]

lemma extendSchedule_zNode_left_prefix {i j : I} {n : N}
    (hi : prefixUsesNode paths x f₁ i n) (hj : ¬ prefixUsesNode paths x f₁ j n) :
    (extendSchedule paths x f₁ sol₁ sol₂ shift).zNode i j n = true := by
  classical
  simp [extendSchedule, hi, hj]

lemma extendSchedule_zNode_right_prefix {i j : I} {n : N}
    (hi : ¬ prefixUsesNode paths x f₁ i n) (hj : prefixUsesNode paths x f₁ j n) :
    (extendSchedule paths x f₁ sol₁ sol₂ shift).zNode i j n = false := by
  classical
  simp [extendSchedule, hi, hj]

lemma extendSchedule_zNode_neither_prefix {i j : I} {n : N}
    (hi : ¬ prefixUsesNode paths x f₁ i n) (hj : ¬ prefixUsesNode paths x f₁ j n) :
    (extendSchedule paths x f₁ sol₁ sol₂ shift).zNode i j n = sol₂.zNode i j n := by
  classical
  simp [extendSchedule, hi, hj]

lemma extendSchedule_zSlot_prefix {i : I} {n : N} {l : ℕ}
    (hi : prefixUsesNode paths x f₁ i n) :
    (extendSchedule paths x f₁ sol₁ sol₂ shift).zSlot i n l = sol₁.zSlot i n l := by
  classical
  simp [extendSchedule, hi]

lemma extendSchedule_zSlot_suffix {i : I} {n : N} {l : ℕ}
    (hi : ¬ prefixUsesNode paths x f₁ i n) :
    (extendSchedule paths x f₁ sol₁ sol₂ shift).zSlot i n l = sol₂.zSlot i n l := by
  classical
  simp [extendSchedule, hi]

end ExtendAPI

section ConcatHelpers

lemma extendSchedule_stageTravelTime {I N E : Type*} [LT I]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net}
    {x : SystemState I} (hx : IsValidState paths x)
    {f₁ : I → ℕ} {M₁ : ℝ} {sol₁ : Schedule I N E}
    (hsol₁ : IsFeasibleSchedule paths x f₁ M₁ sol₁)
    {i : I} {k : ℕ} (hk_ge : f₁ i ≤ k) (hk' : x.posIdx i + k < paths.len i)
    (hr' : (terminalStateOfSchedule paths x f₁ sol₁).posIdx i + (k - f₁ i) < paths.len i) :
    stageTravelTime paths x i k hk' =
      stageTravelTime paths (terminalStateOfSchedule paths x f₁ sol₁) i (k - f₁ i) hr' := by
  have h2' : x.posIdx i + (f₁ i + (k - f₁ i)) < paths.len i := by omega
  have hfrac : f₁ i = 0 → x.edgeFrac i = 0 := fun _ ↦ by
    have hnot : x.atNode i = true := by
      cases h : x.atNode i
      · exfalso; have := (hsol₁.horizon_valid i).2 h; omega
      · rfl
    exact (hx.atNode_spec i hnot).1
  have heq1 := stageTravelTime_shift_zero paths i (k - f₁ i) rfl hfrac rfl hr' h2'
  have h_idx : k = f₁ i + (k - f₁ i) := by omega
  have heq_rhs : stageTravelTime paths x i (f₁ i + (k - f₁ i)) h2' =
      stageTravelTime paths x i k hk' := by
    congr 1; exact h_idx.symm
  exact (heq1.trans heq_rhs).symm

lemma zSlot_tail_of_term {I N E : Type*} [LT I]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net}
    {x : SystemState I} {f₁ f₂ : I → ℕ} {M₁ M₂ : ℝ} {sol₁ sol₂ : Schedule I N E}
    (hsol₁ : IsFeasibleSchedule paths x f₁ M₁ sol₁)
    (hsol₂ : IsFeasibleSchedule paths (terminalStateOfSchedule paths x f₁ sol₁) f₂ M₂ sol₂)
    {i : I} (hnt : net.isTerminal (paths.nodeAt i (x.posIdx i + f₁ i)) = false)
    {l : ℕ} (hl : l < net.slotCount (paths.nodeAt i (x.posIdx i + f₁ i)))
    (hzi : sol₁.zSlot i (paths.nodeAt i (x.posIdx i + f₁ i)) l = true) :
    sol₂.zSlot i (paths.nodeAt i (x.posIdx i + f₁ i)) l = true := by
  have heq : l = (terminalStateOfSchedule paths x f₁ sol₁).slot i :=
    (terminalStateOfSchedule_zSlot_iff hsol₁ i hnt hl).mp hzi
  rw [heq]
  exact hsol₂.init_slot i (terminalStateOfSchedule_atNode paths x f₁ sol₁ i) hnt

lemma not_prefixUsesEdge_of_ge {I N E : Type*} {net : RailwayNetwork N E}
    {paths : TrainPaths I N E net} {x : SystemState I} {f₁ : I → ℕ}
    {i : I} {k : ℕ} (hk : f₁ i ≤ k) (hk_len : x.posIdx i + k < paths.len i) :
    ¬ prefixUsesEdge paths x f₁ i (paths.edgeAt i (x.posIdx i + k) hk_len) :=
  fun ⟨k', hk'_lt, hk'', he'⟩ ↦ by
    have := paths.edgeAt_inj hk'' hk_len he'
    omega

lemma not_prefixUsesNode_of_gt {I N E : Type*} {net : RailwayNetwork N E}
    {paths : TrainPaths I N E net} {x : SystemState I}
    {f₁ : I → ℕ} {i : I} {k : ℕ} (hk_gt : f₁ i < k)
    (hk_le : x.posIdx i + k ≤ paths.len i) :
    ¬ prefixUsesNode paths x f₁ i (paths.nodeAt i (x.posIdx i + k)) :=
  fun ⟨k', hk', hn'⟩ ↦ by
    have hle : x.posIdx i + k' ≤ paths.len i := by omega
    have := paths.nodeAt_inj hk_le hle hn'.symm
    omega

lemma extendSchedule_horizon_valid {I N E : Type*} [LT I]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net}
    {x : SystemState I} (hx : IsValidState paths x)
    {f₁ f₂ : I → ℕ} {M₁ M₂ : ℝ} {sol₁ sol₂ : Schedule I N E}
    (hsol₁ : IsFeasibleSchedule paths x f₁ M₁ sol₁)
    (hsol₂ : IsFeasibleSchedule paths (terminalStateOfSchedule paths x f₁ sol₁) f₂ M₂ sol₂) :
    IsHorizonFor paths x (fun i ↦ f₁ i + f₂ i) := fun i ↦ by
  have h1 := (hsol₁.horizon_valid i).1
  have h2 := (hsol₂.horizon_valid i).1
  have h1at := (hsol₁.horizon_valid i).2
  rw [remLen_def] at h1 h2 ⊢
  rw [terminalStateOfSchedule_posIdx] at h2
  have hle1 := hx.posIdx_le i
  refine ⟨?_, fun hi ↦ ?_⟩
  · change f₁ i + f₂ i ≤ paths.len i - x.posIdx i
    omega
  · have := h1at hi
    change 1 ≤ f₁ i + f₂ i
    omega

lemma extendSchedule_horizon_bounds {I N E : Type*} [LT I]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net}
    {x : SystemState I} (hx : IsValidState paths x)
    {f₁ f₂ : I → ℕ} {M₁ M₂ : ℝ} {sol₁ sol₂ : Schedule I N E}
    (hsol₁ : IsFeasibleSchedule paths x f₁ M₁ sol₁)
    (hsol₂ : IsFeasibleSchedule paths (terminalStateOfSchedule paths x f₁ sol₁) f₂ M₂ sol₂)
    (i : I) :
    x.posIdx i ≤ paths.len i ∧ f₁ i ≤ paths.len i - x.posIdx i ∧
      f₁ i + f₂ i ≤ paths.len i - x.posIdx i := by
  have hxi := hx.posIdx_le i
  have h1 := (hsol₁.horizon_valid i).1
  have h2 := (extendSchedule_horizon_valid hx hsol₁ hsol₂ i).1
  rw [remLen_def] at h1 h2
  exact ⟨hxi, h1, h2⟩

lemma extendSchedule_y_bound_all {I N E : Type*} [LT I]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net}
    {x : SystemState I} (hx : IsValidState paths x)
    {f₁ f₂ : I → ℕ} {M₁ M₂ shift T₂ : ℝ} {sol₁ sol₂ : Schedule I N E}
    (hsol₁ : IsFeasibleSchedule paths x f₁ M₁ sol₁)
    (hsol₂ : IsFeasibleSchedule paths (terminalStateOfSchedule paths x f₁ sol₁) f₂ M₂ sol₂)
    (hT₁_bound : ∀ i k (hk : k < f₁ i),
      have hk' : x.posIdx i + k < paths.len i := by
        have := (hsol₁.horizon_valid i).1; rw [remLen_def] at this; omega
      sol₁.y i k + stageTravelTime paths x i k hk' ≤ shift)
    (hT₂_nonneg : 0 ≤ T₂)
    (hT₂_bound : ∀ i r (hr : r < f₂ i),
      have hr' : (terminalStateOfSchedule paths x f₁ sol₁).posIdx i + r < paths.len i := by
        have := (hsol₂.horizon_valid i).1; rw [remLen_def] at this; omega
      sol₂.y i r + stageTravelTime paths (terminalStateOfSchedule paths x f₁ sol₁) i r hr' ≤ T₂)
    {i : I} {k : ℕ} (hk : k < f₁ i + f₂ i)
    (hk' : x.posIdx i + k < paths.len i) :
    (extendSchedule paths x f₁ sol₁ sol₂ shift).y i k + stageTravelTime paths x i k hk' ≤
      shift + T₂ := by
  by_cases hk1 : k < f₁ i
  · rw [extendSchedule_y_lt _ _ _ _ _ _ hk1]
    have := hT₁_bound i k hk1
    linarith
  · have hge : f₁ i ≤ k := Nat.le_of_not_lt hk1
    rw [extendSchedule_y_ge _ _ _ _ _ _ hge]
    have hr : k - f₁ i < f₂ i := by omega
    have hr' : (terminalStateOfSchedule paths x f₁ sol₁).posIdx i + (k - f₁ i) < paths.len i := by
      have := (hsol₂.horizon_valid i).1; rw [remLen_def] at this; omega
    have h2 := hT₂_bound i (k - f₁ i) hr
    rw [extendSchedule_stageTravelTime hx hsol₁ hge hk' hr']
    linarith

lemma extendSchedule_hedge {I N E : Type*} [LinearOrder I]
    {net : RailwayNetwork N E} {paths : TrainPaths I N E net}
    {x : SystemState I} (hx : IsValidState paths x)
    {f₁ f₂ : I → ℕ} {M₁ M₂ shift T₂ : ℝ} {sol₁ sol₂ : Schedule I N E}
    (hsol₁ : IsFeasibleSchedule paths x f₁ M₁ sol₁)
    (hsol₂ : IsFeasibleSchedule paths (terminalStateOfSchedule paths x f₁ sol₁) f₂ M₂ sol₂)
    (hT₁_bound : ∀ i k (hk : k < f₁ i),
      have hk' : x.posIdx i + k < paths.len i := by
        have := (hsol₁.horizon_valid i).1; rw [remLen_def] at this; omega
      sol₁.y i k + stageTravelTime paths x i k hk' ≤ shift)
    (hT₂_nonneg : 0 ≤ T₂)
    (hT₂_bound : ∀ i r (hr : r < f₂ i),
      have hr' : (terminalStateOfSchedule paths x f₁ sol₁).posIdx i + r < paths.len i := by
        have := (hsol₂.horizon_valid i).1; rw [remLen_def] at this; omega
      sol₂.y i r + stageTravelTime paths (terminalStateOfSchedule paths x f₁ sol₁) i r hr' ≤ T₂)
    {i j : I} (hij : i < j) {ki : ℕ} (hki : ki < f₁ i + f₂ i)
    {kj : ℕ} (hkj : kj < f₁ j + f₂ j) {e : E}
    (hki' : x.posIdx i + ki < paths.len i) (hkj' : x.posIdx j + kj < paths.len j)
    (hc : paths.edgesConflict i (x.posIdx i + ki) hki' j (x.posIdx j + kj) hkj' e) :
    ((extendSchedule paths x f₁ sol₁ sol₂ shift).zEdge i j e = true →
      (extendSchedule paths x f₁ sol₁ sol₂ shift).y i ki + stageTravelTime paths x i ki hki' ≤
        (extendSchedule paths x f₁ sol₁ sol₂ shift).y j kj) ∧
    ((extendSchedule paths x f₁ sol₁ sol₂ shift).zEdge i j e = false →
      (extendSchedule paths x f₁ sol₁ sol₂ shift).y j kj + stageTravelTime paths x j kj hkj' ≤
        (extendSchedule paths x f₁ sol₁ sol₂ shift).y i ki) ∧
    (extendSchedule paths x f₁ sol₁ sol₂ shift).y j kj + stageTravelTime paths x j kj hkj' ≤
      shift + T₂ ∧
    (extendSchedule paths x f₁ sol₁ sol₂ shift).y i ki + stageTravelTime paths x i ki hki' ≤
      shift + T₂ := by
  set x' := terminalStateOfSchedule paths x f₁ sol₁
  have hc_edges := (TrainPaths.edgesConflict_iff paths).mp hc
  have hei : paths.edgeAt i (x.posIdx i + ki) hki' = e := hc_edges.1
  have hej : paths.edgeAt j (x.posIdx j + kj) hkj' = e := hc_edges.2.1
  refine ⟨?_, ?_, extendSchedule_y_bound_all hx hsol₁ hsol₂ hT₁_bound hT₂_nonneg hT₂_bound hkj hkj',
    extendSchedule_y_bound_all hx hsol₁ hsol₂ hT₁_bound hT₂_nonneg hT₂_bound hki hki'⟩
  · intro hz
    by_cases hpi : ki < f₁ i <;> by_cases hpj : kj < f₁ j
    · have huse_i : prefixUsesEdge paths x f₁ i e := ⟨ki, hpi, hki', hei⟩
      have huse_j : prefixUsesEdge paths x f₁ j e := ⟨kj, hpj, hkj', hej⟩
      rw [extendSchedule_zEdge_both_prefix _ _ _ _ _ _ huse_i huse_j] at hz
      rw [extendSchedule_y_lt _ _ _ _ _ _ hpi, extendSchedule_y_lt _ _ _ _ _ _ hpj]
      have hec := (hsol₁.edge_conflicts i j hij ki hpi kj hpj e hc).2
      rw [hz, boolToReal_def] at hec
      simpa using hec
    · have hgej : f₁ j ≤ kj := Nat.le_of_not_lt hpj
      rw [extendSchedule_y_lt _ _ _ _ _ _ hpi, extendSchedule_y_ge _ _ _ _ _ _ hgej]
      have h1 := hT₁_bound i ki hpi
      have h02 := hsol₂.y_nonneg j (kj - f₁ j) (by omega)
      linarith
    · have hnot_i : ¬ prefixUsesEdge paths x f₁ i e := by
        simpa only [hei] using not_prefixUsesEdge_of_ge (Nat.le_of_not_lt hpi) hki'
      have huse_j : prefixUsesEdge paths x f₁ j e := ⟨kj, hpj, hkj', hej⟩
      rw [extendSchedule_zEdge_right_prefix _ _ _ _ _ _ hnot_i huse_j] at hz
      cases hz
    · have hgei : f₁ i ≤ ki := Nat.le_of_not_lt hpi
      have hgej : f₁ j ≤ kj := Nat.le_of_not_lt hpj
      have hnot_i : ¬ prefixUsesEdge paths x f₁ i e := by
        simpa only [hei] using not_prefixUsesEdge_of_ge hgei hki'
      have hnot_j : ¬ prefixUsesEdge paths x f₁ j e := by
        simpa only [hej] using not_prefixUsesEdge_of_ge hgej hkj'
      rw [extendSchedule_zEdge_neither_prefix _ _ _ _ _ _ hnot_i hnot_j] at hz
      rw [extendSchedule_y_ge _ _ _ _ _ _ hgei, extendSchedule_y_ge _ _ _ _ _ _ hgej]
      have hri : ki - f₁ i < f₂ i := by omega
      have hrj : kj - f₁ j < f₂ j := by omega
      have hri' : x'.posIdx i + (ki - f₁ i) < paths.len i := by
        have := (hsol₂.horizon_valid i).1; rw [remLen_def] at this; omega
      have hrj' : x'.posIdx j + (kj - f₁ j) < paths.len j := by
        have := (hsol₂.horizon_valid j).1; rw [remLen_def] at this; omega
      have hc2 : paths.edgesConflict i (x'.posIdx i + (ki - f₁ i)) hri'
          j (x'.posIdx j + (kj - f₁ j)) hrj' e := by
        have hi_eq : x'.posIdx i + (ki - f₁ i) = x.posIdx i + ki := by
          rw [terminalStateOfSchedule_posIdx]; omega
        have hj_eq : x'.posIdx j + (kj - f₁ j) = x.posIdx j + kj := by
          rw [terminalStateOfSchedule_posIdx]; omega
        rw [TrainPaths.edgesConflict_iff]
        refine ⟨?_, ?_, ?_⟩
        · simp only [TrainPaths.edgeAt_def, hi_eq]; exact hei
        · simp only [TrainPaths.edgeAt_def, hj_eq]; exact hej
        · rcases hc_edges.2.2 with hd | ⟨hn1, hn2⟩
          · exact Or.inl hd
          · right; rw [hi_eq, hj_eq]; exact ⟨hn1, hn2⟩
      have hec := (hsol₂.edge_conflicts i j hij (ki - f₁ i) hri (kj - f₁ j) hrj e hc2).2
      rw [hz, boolToReal_def] at hec
      simp only [↓reduceIte, sub_self, mul_zero, sub_zero] at hec
      rw [extendSchedule_stageTravelTime hx hsol₁ hgei hki' hri']
      linarith
  · intro hz
    by_cases hpi : ki < f₁ i <;> by_cases hpj : kj < f₁ j
    · have huse_i : prefixUsesEdge paths x f₁ i e := ⟨ki, hpi, hki', hei⟩
      have huse_j : prefixUsesEdge paths x f₁ j e := ⟨kj, hpj, hkj', hej⟩
      rw [extendSchedule_zEdge_both_prefix _ _ _ _ _ _ huse_i huse_j] at hz
      rw [extendSchedule_y_lt _ _ _ _ _ _ hpi, extendSchedule_y_lt _ _ _ _ _ _ hpj]
      have hec := (hsol₁.edge_conflicts i j hij ki hpi kj hpj e hc).1
      rw [hz, boolToReal_def] at hec
      simpa using hec
    · have huse_i : prefixUsesEdge paths x f₁ i e := ⟨ki, hpi, hki', hei⟩
      have hnot_j : ¬ prefixUsesEdge paths x f₁ j e := by
        simpa only [hej] using not_prefixUsesEdge_of_ge (Nat.le_of_not_lt hpj) hkj'
      rw [extendSchedule_zEdge_left_prefix _ _ _ _ _ _ huse_i hnot_j] at hz
      cases hz
    · have hgei : f₁ i ≤ ki := Nat.le_of_not_lt hpi
      rw [extendSchedule_y_ge _ _ _ _ _ _ hgei, extendSchedule_y_lt _ _ _ _ _ _ hpj]
      have h1 := hT₁_bound j kj hpj
      have h02 := hsol₂.y_nonneg i (ki - f₁ i) (by omega)
      linarith
    · have hgei : f₁ i ≤ ki := Nat.le_of_not_lt hpi
      have hgej : f₁ j ≤ kj := Nat.le_of_not_lt hpj
      have hnot_i : ¬ prefixUsesEdge paths x f₁ i e := by
        simpa only [hei] using not_prefixUsesEdge_of_ge hgei hki'
      have hnot_j : ¬ prefixUsesEdge paths x f₁ j e := by
        simpa only [hej] using not_prefixUsesEdge_of_ge hgej hkj'
      rw [extendSchedule_zEdge_neither_prefix _ _ _ _ _ _ hnot_i hnot_j] at hz
      rw [extendSchedule_y_ge _ _ _ _ _ _ hgei, extendSchedule_y_ge _ _ _ _ _ _ hgej]
      have hri : ki - f₁ i < f₂ i := by omega
      have hrj : kj - f₁ j < f₂ j := by omega
      have hri' : x'.posIdx i + (ki - f₁ i) < paths.len i := by
        have := (hsol₂.horizon_valid i).1; rw [remLen_def] at this; omega
      have hrj' : x'.posIdx j + (kj - f₁ j) < paths.len j := by
        have := (hsol₂.horizon_valid j).1; rw [remLen_def] at this; omega
      have hc2 : paths.edgesConflict i (x'.posIdx i + (ki - f₁ i)) hri'
          j (x'.posIdx j + (kj - f₁ j)) hrj' e := by
        have hi_eq : x'.posIdx i + (ki - f₁ i) = x.posIdx i + ki := by
          rw [terminalStateOfSchedule_posIdx]; omega
        have hj_eq : x'.posIdx j + (kj - f₁ j) = x.posIdx j + kj := by
          rw [terminalStateOfSchedule_posIdx]; omega
        rw [TrainPaths.edgesConflict_iff]
        refine ⟨?_, ?_, ?_⟩
        · simp only [TrainPaths.edgeAt_def, hi_eq]; exact hei
        · simp only [TrainPaths.edgeAt_def, hj_eq]; exact hej
        · rcases hc_edges.2.2 with hd | ⟨hn1, hn2⟩
          · exact Or.inl hd
          · right; rw [hi_eq, hj_eq]; exact ⟨hn1, hn2⟩
      have hec := (hsol₂.edge_conflicts i j hij (ki - f₁ i) hri (kj - f₁ j) hrj e hc2).1
      rw [hz, boolToReal_def] at hec
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero] at hec
      rw [extendSchedule_stageTravelTime hx hsol₁ hgej hkj' hrj']
      linarith

end ConcatHelpers

end Papers.arxiv_2105_03924
