/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Papadimitriou, Binghui Peng,
   "Public Goods Games in Directed Networks", arXiv:2106.00718,
   https://arxiv.org/abs/2106.00718. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00718.GeneralizedCircuit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Divisible Best-Shot and Weakest-Link Public Goods Games (`arXiv:2106.00718`, Sections 5.2–5.3)

This file formalizes the remaining two divisible public goods models from Section 5:

1. **Best-shot / max utility (Section 5.2)**: a compiling counterexample to the literal
   `U(s) = max {1, s}` typo (`main.tex:890`), pure-equilibrium `{0, 1}` restriction and odd-cycle
   non-existence under the intended `U(s) = min {1, s}`, strict/weak dominance of actions outside
   `{0, 1}`, and the mixed-equilibrium reduction (**Theorem 5.4**).
2. **Weakest-link / min utility (Section 5.3)**: existence of multiple trivial constant pure Nash
   equilibria (`s ≡ c` for every `c ∈ [0, 1]`) whenever every player has at least one in-neighbor.

## Main definitions

* `Papers.arxiv_2106_00718.inNeighborsMax`, `divisibleBestShotUtility`,
  `IsDivisibleBestShotPureNE`, `divisibleBestShotBinaryExpectedUtility`,
  `IsApproxDivisibleBestShotBinaryWSNE`, `divisibleBestShotBinarySearch`: best-shot model.
* `Papers.arxiv_2106_00718.divisibleWeakestLinkUtility`, `IsDivisibleWeakestLinkPureNE`:
  weakest-link model.

## Main results

* `Papers.arxiv_2106_00718.counterexample_bestShot_max_typo`: disproof of pure NE existence under
  the literal `U(s) = max {1, s}` typo in `main.tex:890`.
* `Papers.arxiv_2106_00718.isDivisibleBestShotPureNE_zero_or_one`,
  `oddCycle_not_hasDivisibleBestShotPureNE`, `bestShot_gt_one_strictly_dominated`,
  `bestShot_Ioo_weakly_dominated_by_binary`: Section 5.2 structural characterizations.
* `Papers.arxiv_2106_00718.gcircuitSearch_searchReducible_divisibleBestShotBinarySearch`:
  **Theorem 5.4**.
* `Papers.arxiv_2106_00718.isDivisibleWeakestLinkPureNE_const_zero`,
  `isDivisibleWeakestLinkPureNE_const_c`: Section 5.3 weakest-link equilibria.

## References

* Christos Papadimitriou and Binghui Peng, *Public Goods Games in Directed Networks*,
  arXiv:2106.00718 (EC '21), Sections 5.2–5.3.
-/

public section

namespace Papers.arxiv_2106_00718

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM

/-! ### Section 5.2: Best-Shot (Max) Utility (`main.tex:879-899`) -/

section BestShot

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Maximum provision among in-neighbors of `i` (returning `0` when `inNeighbors G i = ∅`,
matching `max_{j ∈ N_i} s_j` for nonnegative strategies). -/
@[expose] noncomputable def inNeighborsMax (G : Digraph V) [DecidableRel G.Adj]
    (s : V → ℝ) (i : V) : ℝ :=
  (inNeighbors G i).fold max 0 s

private theorem inNeighborsMax_nonneg (G : Digraph V) [DecidableRel G.Adj] (s : V → ℝ) (i : V) :
    0 ≤ inNeighborsMax G s i := by
  unfold inNeighborsMax
  induction (inNeighbors G i) using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.fold_insert ha]
    exact le_trans ih (le_max_right _ _)

private theorem inNeighborsMax_update_self (G : Digraph V) [DecidableRel G.Adj]
    (s : V → ℝ) (i : V) (t : ℝ) :
    inNeighborsMax G (Function.update s i t) i = inNeighborsMax G s i := by
  unfold inNeighborsMax
  refine Finset.fold_congr fun j hj ↦ ?_
  have hne : j ≠ i := (mem_inNeighbors.mp hj).1
  exact Function.update_of_ne hne t s

/-- Utility of player `i` in the divisible best-shot (max) public goods game:
`U(max(s_i, max_{j ∈ N_i} s_j)) - p * s_i`. -/
@[expose] noncomputable def divisibleBestShotUtility (U : ℝ → ℝ) (p : ℝ)
    (G : Digraph V) [DecidableRel G.Adj] (s : V → ℝ) (i : V) : ℝ :=
  U (max (s i) (inNeighborsMax G s i)) - p * s i

/-- Pure Nash equilibrium of the divisible best-shot (max) public goods game over `s_i ≥ 0`. -/
@[expose] def IsDivisibleBestShotPureNE (U : ℝ → ℝ) (p : ℝ)
    (G : Digraph V) [DecidableRel G.Adj] (s : V → ℝ) : Prop :=
  (∀ i, 0 ≤ s i) ∧
  ∀ i (t : ℝ), 0 ≤ t →
    divisibleBestShotUtility U p G (Function.update s i t) i ≤
      divisibleBestShotUtility U p G s i

/-- **Counterexample to the literal `U(s) = max {1, s}` typo in Theorem 5.4 (`main.tex:890`)**:
For `U(s) = max {1, s}` and any `0 < p < 1`, no finite nonempty directed network admits a pure
Nash equilibrium because `U(max(t, m)) - p * t = (1 - p) * t → +∞` as `t → +∞`. -/
theorem counterexample_bestShot_max_typo [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ ∃ s : V → ℝ, IsDivisibleBestShotPureNE (fun t ↦ max 1 t) p G s := by
  rintro ⟨s, hnn, hne⟩
  obtain ⟨i⟩ := ‹Nonempty V›
  let M : ℝ := max 1 (max (s i) (inNeighborsMax G s i))
  let t : ℝ := (M + 1) / (1 - p) + 1
  have h1p : 0 < 1 - p := by linarith
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMs : s i ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMm : inNeighborsMax G s i ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have ht_ge1 : 1 ≤ t := by
    dsimp only [t]
    have : 0 ≤ (M + 1) / (1 - p) := div_nonneg (by linarith) h1p.le
    linarith
  have ht_geM : M ≤ t := by
    dsimp only [t]
    have h1 : M + 1 ≤ (M + 1) / (1 - p) := by
      rw [le_div_iff₀ h1p]; nlinarith
    linarith
  have hdev := hne i t (by linarith)
  unfold divisibleBestShotUtility at hdev
  rw [Function.update_self, inNeighborsMax_update_self] at hdev
  dsimp only at hdev
  have hlhs : max 1 (max t (inNeighborsMax G s i)) = t := by
    rw [max_eq_left (le_trans hMm ht_geM), max_eq_right ht_ge1]
  have hrhs : max 1 (max (s i) (inNeighborsMax G s i)) = M := rfl
  rw [hlhs, hrhs] at hdev
  have hstrict : M < (1 - p) * t := by
    dsimp only [t]
    have heq : (1 - p) * ((M + 1) / (1 - p) + 1) = M + 1 + (1 - p) := by
      field_simp [h1p.ne']
    linarith
  have hps : 0 ≤ p * s i := mul_nonneg hp0.le (hnn i)
  linarith

/-- **Section 5.2 pure-equilibrium characterization (`main.tex:881`)**:
Under the intended concave-capped valuation `U(s) = min {1, s}` with `0 < p < 1`, every pure Nash
equilibrium of the divisible best-shot game satisfies `s i ∈ {0, 1}` for all `i`. -/
theorem isDivisibleBestShotPureNE_zero_or_one (G : Digraph V) [DecidableRel G.Adj]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {s : V → ℝ}
    (hs : IsDivisibleBestShotPureNE (fun t ↦ min 1 t) p G s) (i : V) :
    s i = 0 ∨ s i = 1 := by
  by_contra h
  push Not at h
  rcases h with ⟨h0, h1⟩
  have hpos : 0 < s i := lt_of_le_of_ne (hs.1 i) (Ne.symm h0)
  let m : ℝ := inNeighborsMax G s i
  have hm0 : 0 ≤ m := inNeighborsMax_nonneg G s i
  rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
  · rcases le_or_gt (s i) m with hlem | hgtm
    · -- Deviate to `0`: same max `m`, strictly smaller cost
      have hdev := hs.2 i 0 le_rfl
      unfold divisibleBestShotUtility at hdev
      rw [Function.update_self, inNeighborsMax_update_self] at hdev
      change min 1 (max 0 m) - p * 0 ≤ min 1 (max (s i) m) - p * s i at hdev
      rw [max_eq_right hm0, max_eq_right hlem] at hdev
      nlinarith
    · -- Deviate to `1`: gain `(1 - p) * (1 - s i) > 0`
      have hdev := hs.2 i 1 zero_le_one
      unfold divisibleBestShotUtility at hdev
      rw [Function.update_self, inNeighborsMax_update_self] at hdev
      change min 1 (max 1 m) - p * 1 ≤ min 1 (max (s i) m) - p * s i at hdev
      have hl : min 1 (max 1 m) = 1 := min_eq_left (le_max_left _ _)
      have hr : min 1 (max (s i) m) = s i := by
        rw [max_eq_left hgtm.le, min_eq_right hlt1.le]
      rw [hl, hr] at hdev
      nlinarith
  · -- `s i > 1`: deviate to `1`, same capped value `1`, strictly smaller cost
    have hdev := hs.2 i 1 zero_le_one
    unfold divisibleBestShotUtility at hdev
    rw [Function.update_self, inNeighborsMax_update_self] at hdev
    change min 1 (max 1 m) - p * 1 ≤ min 1 (max (s i) m) - p * s i at hdev
    have hl : min 1 (max 1 m) = 1 := min_eq_left (le_max_left _ _)
    have hr : min 1 (max (s i) m) = 1 := min_eq_left (le_trans hgt1.le (le_max_left _ _))
    rw [hl, hr] at hdev
    nlinarith

/-- **Section 5.2 non-existence of pure NE (`main.tex:881-882`)**:
On the directed `(2k + 3)`-cycle (`k : ℕ`, `0 < p < 1`), the divisible best-shot game with
`U(s) = min {1, s}` has no pure Nash equilibrium. -/
theorem oddCycle_not_hasDivisibleBestShotPureNE (k : ℕ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ ∃ s : Fin (2 * k + 3) → ℝ,
      IsDivisibleBestShotPureNE (fun t ↦ min 1 t) p (directedCycle (2 * k + 3)) s := by
  rintro ⟨s, hs⟩
  apply oddCycle_not_hasPureNash k hp0 hp1
  let sb : Fin (2 * k + 3) → Bool := fun i ↦ decide (s i = 1)
  refine ⟨sb, fun i ↦ ?_⟩
  have h01 : ∀ j, s j = 0 ∨ s j = 1 := isDivisibleBestShotPureNE_zero_or_one _ hp0 hp1 hs
  have hval : ∀ j, s j = if sb j then 1 else 0 := fun j ↦ by
    rcases h01 j with hj | hj <;> simp [sb, hj]
  have hmax_iff : inNeighborsMax (directedCycle (2 * k + 3)) s i = 0 ↔
      inNeighborCount (directedCycle (2 * k + 3)) sb i = 0 := by
    have h01_m : ∀ S : Finset (Fin (2 * k + 3)),
        S.fold max (0 : ℝ) s = 0 ↔ ∀ j ∈ S, sb j = false := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | @insert a T ha ih =>
        rw [Finset.fold_insert ha]
        have hT0 : 0 ≤ T.fold max (0 : ℝ) s := by
          clear ih ha
          induction T using Finset.induction with
          | empty => simp
          | @insert b U hb ihU =>
            rw [Finset.fold_insert hb]
            exact le_trans ihU (le_max_right _ _)
        constructor
        · intro hmax
          have ha0 : s a = 0 := by
            rcases h01 a with ha0 | ha1
            · exact ha0
            · exfalso
              have : (1 : ℝ) ≤ max (s a) (T.fold max 0 s) := by
                rw [ha1]; exact le_max_left _ _
              linarith
          have hT : T.fold max 0 s = 0 := by
            rw [ha0, max_eq_right hT0] at hmax; exact hmax
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hjT
          · simp [sb, ha0]
          · exact (ih.mp hT) j hjT
        · intro hall
          have ha_f : sb a = false := hall a (Finset.mem_insert_self a T)
          have ha0 : s a = 0 := by rw [hval a, ha_f]; rfl
          have hT : T.fold max 0 s = 0 :=
            ih.mpr fun j hj ↦ hall j (Finset.mem_insert_of_mem hj)
          rw [ha0, hT, max_self]
    rw [inNeighborsMax, h01_m, inNeighborCount_eq_card]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    refine forall₂_congr fun j _ ↦ ?_
    cases sb j <;> simp
  have hmax_01 : inNeighborsMax (directedCycle (2 * k + 3)) s i = 0 ∨
      inNeighborsMax (directedCycle (2 * k + 3)) s i = 1 := by
    have hgen : ∀ S : Finset (Fin (2 * k + 3)),
        S.fold max (0 : ℝ) s = 0 ∨ S.fold max (0 : ℝ) s = 1 := by
      intro S
      induction S using Finset.induction with
      | empty => exact Or.inl rfl
      | @insert a T ha ih =>
        rw [Finset.fold_insert ha]
        rcases h01 a with ha0 | ha0 <;> rcases ih with hT0 | hT0 <;>
          simp [ha0, hT0]
    exact hgen _
  intro a
  rcases hmax_01 with hm0 | hm1
  · have hcnt0 : inNeighborCount (directedCycle (2 * k + 3)) sb i = 0 := hmax_iff.mp hm0
    have hsi1 : s i = 1 := by
      rcases h01 i with h0 | h1
      · exfalso
        have hdev := hs.2 i 1 zero_le_one
        unfold divisibleBestShotUtility at hdev
        rw [Function.update_self, inNeighborsMax_update_self, hm0, h0] at hdev
        norm_num at hdev; linarith
      · exact h1
    have hsbi : sb i = true := by simp [sb, hsi1]
    rw [indivisibleUtility_of_true _ _ _ hsbi]
    cases a
    · rw [indivisibleUtility_update_false, hcnt0]; simp; linarith
    · rw [indivisibleUtility_update_true, hcnt0]
  · have hcnt_ne : inNeighborCount (directedCycle (2 * k + 3)) sb i ≠ 0 := fun h0 ↦ by
      have := hmax_iff.mpr h0; linarith
    have hsi0 : s i = 0 := by
      rcases h01 i with h0 | h1
      · exact h0
      · exfalso
        have hdev := hs.2 i 0 le_rfl
        unfold divisibleBestShotUtility at hdev
        rw [Function.update_self, inNeighborsMax_update_self, hm1, h1] at hdev
        norm_num at hdev; linarith
    have hsbi : sb i = false := by simp [sb, hsi0]
    rw [indivisibleUtility_of_false _ _ _ hsbi]
    cases a
    · rw [indivisibleUtility_update_false]
    · rw [indivisibleUtility_update_true, maxComposition_of_ne_zero hcnt_ne, maxComposition_succ]
      linarith

/-- **Strict dominance of `1` over `t > 1` (`main.tex:893`)** in the divisible best-shot game with
`U(s) = min {1, s}` and `0 < p < 1`. -/
theorem bestShot_gt_one_strictly_dominated {p t m : ℝ} (hp0 : 0 < p) (ht : 1 < t) :
    min 1 (max t m) - p * t < min 1 (max 1 m) - p * 1 := by
  rw [min_eq_left (le_trans ht.le (le_max_left _ _)), min_eq_left (le_max_left _ _)]
  nlinarith

/-- **Weak dominance of `(1 - t) δ_0 + t δ_1` over `t ∈ (0, 1)` (`main.tex:894-895`)** in the
divisible best-shot game with `U(s) = min {1, s}`: for every neighbor max `m ≥ 0`, mixing between
`0` (probability `1 - t`) and `1` (probability `t`) achieves at least the payoff of playing `t`,
with strict improvement whenever `t < m < 1`. -/
theorem bestShot_Ioo_weakly_dominated_by_binary {p t m : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hm0 : 0 ≤ m) :
    min 1 (max t m) - p * t ≤
      (1 - t) * (min 1 (max 0 m) - p * 0) + t * (min 1 (max 1 m) - p * 1) ∧
    (t < m → m < 1 →
      min 1 (max t m) - p * t <
        (1 - t) * (min 1 (max 0 m) - p * 0) + t * (min 1 (max 1 m) - p * 1)) := by
  rw [max_eq_right hm0, min_eq_left (le_max_left (1 : ℝ) m)]
  constructor
  · rcases le_total m t with hle | hge
    · rw [max_eq_left hle, min_eq_right ht1.le, min_eq_right (le_trans hle ht1.le)]
      nlinarith
    · rcases le_total m 1 with hm1 | hm1
      · rw [max_eq_right hge, min_eq_right hm1]
        nlinarith
      · rw [max_eq_right hge, min_eq_left hm1]
        nlinarith
  · intro htm hm1
    rw [max_eq_right htm.le, min_eq_right hm1.le]
    nlinarith

/-- Pure-action expected utility of binary action `a ∈ {false, true}` (`0` or `1`) against a
binary-supported divisible best-shot mixed profile `s : V → [0, 1]` (`main.tex:891-898`). -/
@[expose] noncomputable def divisibleBestShotBinaryExpectedUtility (p : ℝ)
    (G : Digraph V) [DecidableRel G.Adj] (s : V → ℝ) (i : V) (a : Bool) : ℝ :=
  if a then min 1 (max 1 0) - p * 1
  else (1 - ∏ j ∈ inNeighbors G i, (1 - s j)) * min 1 1 +
    (∏ j ∈ inNeighbors G i, (1 - s j)) * min 1 0 - p * 0

/-- Under binary support `{0, 1}` (justified by dominance + tie-breaking in `main.tex:891-898`),
the divisible best-shot expected utility equals the indivisible max public goods expected
utility. -/
theorem divisibleBestShotBinaryExpectedUtility_eq_maxPureExpectedUtility (p : ℝ)
    (G : Digraph V) [DecidableRel G.Adj] (s : V → ℝ) (i : V) (a : Bool) :
    divisibleBestShotBinaryExpectedUtility p G s i a = maxPureExpectedUtility G p s i a := by
  unfold divisibleBestShotBinaryExpectedUtility
  cases a <;> simp [maxPureExpectedUtility_true, maxPureExpectedUtility_false]

/-- `ε`-WSNE of the binary-supported divisible best-shot public goods game
(`main.tex:891-898`). -/
@[expose] def IsApproxDivisibleBestShotBinaryWSNE (p ε : ℝ)
    (G : Digraph V) [DecidableRel G.Adj] (s : V → ℝ) : Prop :=
  (∀ i, 0 ≤ s i ∧ s i ≤ 1) ∧
  ∀ i,
    (0 < s i →
      divisibleBestShotBinaryExpectedUtility p G s i false ≤
        divisibleBestShotBinaryExpectedUtility p G s i true + ε) ∧
    (s i < 1 →
      divisibleBestShotBinaryExpectedUtility p G s i true ≤
        divisibleBestShotBinaryExpectedUtility p G s i false + ε)

/-- Encoded search problem for `ε`-WSNE of the binary-supported divisible best-shot game. -/
@[expose] def divisibleBestShotBinarySearch (p ε : ℝ) (G : Graph) (w : List Bool) : Prop :=
  ∃ ss : List ℚ, w = encList encRat ss ∧ ss.length = G.distinctVertices.length ∧
    @IsApproxDivisibleBestShotBinaryWSNE _ _ _ p ε G.toDigraph (graphDigraphDec G)
      (profileOfRatList G ss)

/-- **Theorem 5.4 (`\label{thm:best-shot-ppad}`, `main.tex:885-899`)**:
Constant-accuracy generalized circuits reduce in polynomial time (`SearchReducible`) to finding a
constant-accuracy mixed equilibrium of the binary-supported divisible best-shot public goods
game. -/
theorem gcircuitSearch_searchReducible_divisibleBestShotBinarySearch :
    SearchReducible encGCircuit encGraph (gcircuitSearch thm41GCircuitEps)
      (divisibleBestShotBinarySearch (6065 / 10000) (1 / 100000)) := by
  have heq : divisibleBestShotBinarySearch (6065 / 10000) (1 / 100000) =
      maxPublicGoodsWSNESearch (6065 / 10000) (1 / 100000) := by
    funext G w
    apply propext
    unfold divisibleBestShotBinarySearch
    rw [maxPublicGoodsWSNESearch_iff]
    refine exists_congr fun ss ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    unfold IsApproxDivisibleBestShotBinaryWSNE
    rw [isApproxMaxWSNE_iff]
    simp only [divisibleBestShotBinaryExpectedUtility_eq_maxPureExpectedUtility]
    refine and_congr_right fun _ ↦ forall_congr' fun _ ↦
      and_congr (imp_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
        (imp_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
  rw [heq]
  exact gcircuitSearch_searchReducible_maxPublicGoodsWSNESearch

end BestShot

/-! ### Section 5.3: Weakest-Link (Min) Utility (`main.tex:763`) -/

section WeakestLink

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Utility of player `i` in the divisible weakest-link (min) public goods game:
`U(min(s_i, min_{j ∈ N_i} s_j)) - p * s_i` when `N_i ≠ ∅`, and `U(s_i) - p * s_i` when
`N_i = ∅`. -/
@[expose] noncomputable def divisibleWeakestLinkUtility (U : ℝ → ℝ) (p : ℝ)
    (G : Digraph V) [DecidableRel G.Adj] (s : V → ℝ) (i : V) : ℝ :=
  if hne : (inNeighbors G i).Nonempty then
    U (min (s i) ((inNeighbors G i).inf' hne s)) - p * s i
  else
    U (s i) - p * s i

/-- Pure Nash equilibrium of the divisible weakest-link (min) public goods game over `s_i ≥ 0`. -/
@[expose] def IsDivisibleWeakestLinkPureNE (U : ℝ → ℝ) (p : ℝ)
    (G : Digraph V) [DecidableRel G.Adj] (s : V → ℝ) : Prop :=
  (∀ i, 0 ≤ s i) ∧
  ∀ i (t : ℝ), 0 ≤ t →
    divisibleWeakestLinkUtility U p G (Function.update s i t) i ≤
      divisibleWeakestLinkUtility U p G s i

/-- **Section 5.3 (`main.tex:763`)**: For any valuation `U` and `p > 0`, if every vertex has at
least one in-neighbor then the all-zero profile `s ≡ 0` is a pure Nash equilibrium of the
divisible weakest-link game. -/
theorem isDivisibleWeakestLinkPureNE_const_zero (G : Digraph V) [DecidableRel G.Adj]
    (hnonempty : ∀ i, (inNeighbors G i).Nonempty)
    {U : ℝ → ℝ} {p : ℝ} (hp0 : 0 < p) :
    IsDivisibleWeakestLinkPureNE U p G (fun _ ↦ 0) := by
  refine ⟨fun _ ↦ le_rfl, fun i t ht ↦ ?_⟩
  have hne := hnonempty i
  have hinf : ∀ f : V → ℝ, (∀ j ∈ inNeighbors G i, f j = 0) →
      (inNeighbors G i).inf' hne f = 0 := fun f hf ↦ by
    apply le_antisymm
    · obtain ⟨j, hj⟩ := hnonempty i
      calc (inNeighbors G i).inf' hne f ≤ f j := Finset.inf'_le f hj
        _ = 0 := hf j hj
    · exact Finset.le_inf' hne _ fun j hj ↦ by rw [hf j hj]
  unfold divisibleWeakestLinkUtility
  simp only [hne, ↓reduceDIte, Function.update_self]
  rw [hinf (Function.update (fun _ ↦ (0 : ℝ)) i t) (fun j hj ↦
        Function.update_of_ne (mem_inNeighbors.mp hj).1 t (fun _ ↦ (0 : ℝ))),
      hinf (fun _ ↦ 0) (fun _ _ ↦ rfl), min_eq_right ht, min_self]
  nlinarith

/-- **Section 5.3 multiple equilibria (`main.tex:763`)**: For `U(x) = min {1, x}` with `0 < p < 1`,
if every vertex has at least one in-neighbor then EVERY constant profile `s ≡ c` with `c ∈ [0, 1]`
is a pure Nash equilibrium of the divisible weakest-link game. -/
theorem isDivisibleWeakestLinkPureNE_const_c (G : Digraph V) [DecidableRel G.Adj]
    (hnonempty : ∀ i, (inNeighbors G i).Nonempty)
    {p c : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    IsDivisibleWeakestLinkPureNE (fun x ↦ min 1 x) p G (fun _ ↦ c) := by
  refine ⟨fun _ ↦ hc0, fun i t ht ↦ ?_⟩
  have hne := hnonempty i
  have hinf : ∀ f : V → ℝ, (∀ j ∈ inNeighbors G i, f j = c) →
      (inNeighbors G i).inf' hne f = c := fun f hf ↦ by
    apply le_antisymm
    · obtain ⟨j, hj⟩ := hnonempty i
      calc (inNeighbors G i).inf' hne f ≤ f j := Finset.inf'_le f hj
        _ = c := hf j hj
    · exact Finset.le_inf' hne _ fun j hj ↦ by rw [hf j hj]
  unfold divisibleWeakestLinkUtility
  simp only [hne, ↓reduceDIte, Function.update_self]
  rw [hinf (Function.update (fun _ ↦ c) i t) (fun j hj ↦
        Function.update_of_ne (mem_inNeighbors.mp hj).1 t (fun _ ↦ c)),
      hinf (fun _ ↦ c) (fun _ _ ↦ rfl), min_self, min_eq_right hc1]
  rcases le_total t c with hle | hge
  · rw [min_eq_left hle, min_eq_right (le_trans hle hc1)]
    nlinarith
  · rw [min_eq_right hge, min_eq_right hc1]
    nlinarith

end WeakestLink

end Papers.arxiv_2106_00718
