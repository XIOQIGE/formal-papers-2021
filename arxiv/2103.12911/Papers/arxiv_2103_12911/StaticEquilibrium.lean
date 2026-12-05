module

/- Source paper attribution (adapted work):
   Adapted from: Yijun Chen, Razibul Islam, Elizabeth Ratnam, Ian R. Petersen, and Guodong Shi,
   "Social Shaping of Competitive Equilibriums for Resilient Multi-Agent Systems",
   arXiv:2103.12911 (v1), https://arxiv.org/abs/2103.12911.
   Copyright (c) 2021 Yijun Chen, Razibul Islam, Elizabeth Ratnam, Ian R. Petersen, and
   Guodong Shi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Static Multi-Agent Resource Allocation Equilibria

Formalization of the static decentralized resource allocation models from Yijun Chen,
Razibul Islam, Elizabeth Ratnam, Ian R. Petersen, and Guodong Shi,
*"Social Shaping of Competitive Equilibriums for Resilient Multi-Agent Systems"*
(`arXiv:2103.12911v1`), under standard Lean axioms.

Over a finite agent set `V` with endowments `a : V → ℝ` and concave utilities `f : V → ℝ → ℝ` on
`[0, ∞)`, two architectures are formalized via direct secant-slope separation on `[0, ∞)`:
1. **MAS-SALD**: each agent `i` selects `x i ≥ 0` and trades `a i - x i` at price `lam : ℝ`.
2. **MAS-SALTD**: each agent `i` selects `x i ≥ 0` and `e i : ℝ` with `x i + e i ≤ a i` and
   network clearing `∑ i, e i = 0`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2103_12911`:

- **MAS-SALD**: `staticLoadPayoff`, `IsStaticLoadCompetitiveEquilibrium`,
  `IsStaticLoadSocialWelfareEquilibrium`, `isStaticLoadSocialWelfareEquilibrium_of_competitive`,
  `exists_staticLoadCompetitiveEquilibrium_of_socialWelfare`,
  `exists_staticLoadCompetitiveEquilibrium_iff_socialWelfare`,
  `exists_staticLoadCompetitiveEquilibrium_of_socialWelfare_of_rightSlopeBounded`,
  `exists_staticLoadSocialWelfareEquilibrium`, `exists_staticLoadCompetitiveEquilibrium`,
  `nonneg_price_of_staticLoadCompetitiveEquilibrium_of_monotoneOn`.
- **MAS-SALTD**: `staticTradePayoff`, `IsStaticTradeCompetitiveEquilibrium`,
  `IsStaticTradeSocialWelfareEquilibrium`, `isStaticTradeCompetitiveEquilibrium_sub_of_load`,
  `isStaticLoadCompetitiveEquilibrium_of_trade_sub`, `exists_balancedTrade_of_sum_le`,
  `sum_le_of_trade_feasible`, `isStaticTradeSocialWelfareEquilibrium_of_competitive`,
  `exists_staticTradeCompetitiveEquilibrium_of_socialWelfare`,
  `exists_staticTradeCompetitiveEquilibrium_iff_socialWelfare`,
  `exists_staticTradeCompetitiveEquilibrium_of_socialWelfare_of_rightSlopeBounded`,
  `exists_staticTradeSocialWelfareEquilibrium`, `exists_staticTradeCompetitiveEquilibrium`,
  `nonneg_price_of_staticTradeCompetitiveEquilibrium`.

## Source correspondence

- Section 2.1 (``): Definitions 1–2 (``,
  ``, ``), Theorem 1 (``), and
  Proposition 1 (``).
- Section 2.2 (``): Definitions 3–4 (``,
  ``, ``–``), Theorem 2
  (``), and Proposition 2 (``).

## Formalization Notes

- **Slater interiority condition `0 < ∑ i, a i` in Theorems 1(ii) and 2(ii)**:
  The source proofs of ``(ii) and ``(ii) invoke zero duality gap and dual
  attainment without assuming `0 < ∑ i, a i` (or bounded right-hand derivatives at `0`). When
  `∑ i, a i = 0` — both for `a = 0` and for `a = ![1, -1]` on `Fin 2` — `Real.sqrt` on `[0, ∞)`
  admits `x = 0` (and `e = a`) as a social welfare equilibrium without any finite competitive
  equilibrium price (proved in `Papers.arxiv_2103_12911.StaticExamples`). Under `0 < ∑ i, a i`
  or right-slope boundedness at `0`, dual attainment holds unconditionally.
-/

public section

namespace Papers.arxiv_2103_12911

/-! ### Static load-decision model (MAS-SALD) -/

/-- Combined payoff `f i xi + lam * (a i - xi)` of agent `i` at load `xi` and unit price `lam`. -/
def staticLoadPayoff {V : Type*} (f : V → ℝ → ℝ) (a : V → ℝ) (lam : ℝ) (i : V) (xi : ℝ) : ℝ :=
  f i xi + lam * (a i - xi)

lemma staticLoadPayoff_def {V : Type*} (f : V → ℝ → ℝ) (a : V → ℝ) (lam : ℝ) :
    staticLoadPayoff f a lam = fun i xi ↦ f i xi + lam * (a i - xi) := by rfl

@[simp, grind =] lemma staticLoadPayoff_apply {V : Type*} (f : V → ℝ → ℝ) (a : V → ℝ) (lam : ℝ)
    (i : V) (xi : ℝ) : staticLoadPayoff f a lam i xi = f i xi + lam * (a i - xi) := by rfl

/-- Competitive equilibrium `(lam, x)` for a static load-decision resource allocation problem:
each agent `i` maximizes `staticLoadPayoff f a lam i` on `[0, ∞)` and `∑ i, x i = ∑ i, a i`. -/
def IsStaticLoadCompetitiveEquilibrium {V : Type*} [Fintype V] (f : V → ℝ → ℝ) (a : V → ℝ)
    (lam : ℝ) (x : V → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧
      ∀ xi : ℝ, 0 ≤ xi → staticLoadPayoff f a lam i xi ≤ staticLoadPayoff f a lam i (x i)) ∧
    ∑ i, x i = ∑ i, a i

lemma isStaticLoadCompetitiveEquilibrium_def {V : Type*} [Fintype V] (f : V → ℝ → ℝ)
    (a : V → ℝ) (lam : ℝ) (x : V → ℝ) : IsStaticLoadCompetitiveEquilibrium f a lam x =
      ((∀ i, 0 ≤ x i ∧
          ∀ xi : ℝ, 0 ≤ xi → staticLoadPayoff f a lam i xi ≤ staticLoadPayoff f a lam i (x i)) ∧
        ∑ i, x i = ∑ i, a i) := by rfl

@[simp, grind =] lemma isStaticLoadCompetitiveEquilibrium_iff {V : Type*} [Fintype V]
    {f : V → ℝ → ℝ} {a : V → ℝ} {lam : ℝ} {x : V → ℝ} :
    IsStaticLoadCompetitiveEquilibrium f a lam x ↔
      (∀ i, 0 ≤ x i ∧
          ∀ xi : ℝ, 0 ≤ xi → staticLoadPayoff f a lam i xi ≤ staticLoadPayoff f a lam i (x i)) ∧
        ∑ i, x i = ∑ i, a i := Iff.rfl

/-- Social welfare equilibrium `x` for a static load-decision resource allocation problem:
`0 ≤ x i`, `∑ i, x i = ∑ i, a i`, and `x` maximizes `∑ i, f i (y i)` over feasible loads `y`. -/
def IsStaticLoadSocialWelfareEquilibrium {V : Type*} [Fintype V] (f : V → ℝ → ℝ) (a : V → ℝ)
    (x : V → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = ∑ i, a i ∧
    ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = ∑ i, a i → ∑ i, f i (y i) ≤ ∑ i, f i (x i)

lemma isStaticLoadSocialWelfareEquilibrium_def {V : Type*} [Fintype V] (f : V → ℝ → ℝ)
    (a : V → ℝ) (x : V → ℝ) : IsStaticLoadSocialWelfareEquilibrium f a x =
      ((∀ i, 0 ≤ x i) ∧ ∑ i, x i = ∑ i, a i ∧
        ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = ∑ i, a i → ∑ i, f i (y i) ≤ ∑ i, f i (x i)) := by
  rfl

@[simp, grind =] lemma isStaticLoadSocialWelfareEquilibrium_iff {V : Type*} [Fintype V]
    {f : V → ℝ → ℝ} {a : V → ℝ} {x : V → ℝ} : IsStaticLoadSocialWelfareEquilibrium f a x ↔
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = ∑ i, a i ∧
        ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = ∑ i, a i → ∑ i, f i (y i) ≤ ∑ i, f i (x i) :=
  Iff.rfl

/-! ### Static load-and-trading model (MAS-SALTD) -/

/-- Combined payoff `f i xi + lam * ei` of agent `i` at load `xi` and net trade `ei`. -/
def staticTradePayoff {V : Type*} (f : V → ℝ → ℝ) (lam : ℝ) (i : V) (xi ei : ℝ) : ℝ :=
  f i xi + lam * ei

lemma staticTradePayoff_def {V : Type*} (f : V → ℝ → ℝ) (lam : ℝ) :
    staticTradePayoff f lam = fun i xi ei ↦ f i xi + lam * ei := by rfl

@[simp, grind =] lemma staticTradePayoff_apply {V : Type*} (f : V → ℝ → ℝ) (lam : ℝ) (i : V)
    (xi ei : ℝ) : staticTradePayoff f lam i xi ei = f i xi + lam * ei := by rfl

/-- Competitive equilibrium `(lam, x, e)` for a static load-and-trading resource allocation
problem: each agent `i` maximizes `staticTradePayoff f lam i` subject to `0 ≤ xi` and
`xi + ei ≤ a i`, and total net trades balance (`∑ i, e i = 0`). -/
def IsStaticTradeCompetitiveEquilibrium {V : Type*} [Fintype V] (f : V → ℝ → ℝ) (a : V → ℝ)
    (lam : ℝ) (x e : V → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i + e i ≤ a i ∧
      ∀ xi ei : ℝ, 0 ≤ xi → xi + ei ≤ a i →
        staticTradePayoff f lam i xi ei ≤ staticTradePayoff f lam i (x i) (e i)) ∧
    ∑ i, e i = 0

lemma isStaticTradeCompetitiveEquilibrium_def {V : Type*} [Fintype V] (f : V → ℝ → ℝ)
    (a : V → ℝ) (lam : ℝ) (x e : V → ℝ) : IsStaticTradeCompetitiveEquilibrium f a lam x e =
      ((∀ i, 0 ≤ x i ∧ x i + e i ≤ a i ∧
          ∀ xi ei : ℝ, 0 ≤ xi → xi + ei ≤ a i →
            staticTradePayoff f lam i xi ei ≤ staticTradePayoff f lam i (x i) (e i)) ∧
        ∑ i, e i = 0) := by rfl

@[simp, grind =] lemma isStaticTradeCompetitiveEquilibrium_iff {V : Type*} [Fintype V]
    {f : V → ℝ → ℝ} {a : V → ℝ} {lam : ℝ} {x e : V → ℝ} :
    IsStaticTradeCompetitiveEquilibrium f a lam x e ↔
      (∀ i, 0 ≤ x i ∧ x i + e i ≤ a i ∧
          ∀ xi ei : ℝ, 0 ≤ xi → xi + ei ≤ a i →
            staticTradePayoff f lam i xi ei ≤ staticTradePayoff f lam i (x i) (e i)) ∧
        ∑ i, e i = 0 := Iff.rfl

/-- Social welfare equilibrium `(x, e)` for a static load-and-trading resource allocation problem:
`0 ≤ x i`, `x i + e i ≤ a i`, `∑ i, e i = 0`, and `(x, e)` maximizes `∑ i, f i (y i)` over all
feasible load-trade pairs `(y, d)`. -/
def IsStaticTradeSocialWelfareEquilibrium {V : Type*} [Fintype V] (f : V → ℝ → ℝ) (a : V → ℝ)
    (x e : V → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i + e i ≤ a i) ∧ ∑ i, e i = 0 ∧
    ∀ y d : V → ℝ, (∀ i, 0 ≤ y i ∧ y i + d i ≤ a i) → ∑ i, d i = 0 →
      ∑ i, f i (y i) ≤ ∑ i, f i (x i)

lemma isStaticTradeSocialWelfareEquilibrium_def {V : Type*} [Fintype V] (f : V → ℝ → ℝ)
    (a : V → ℝ) (x e : V → ℝ) : IsStaticTradeSocialWelfareEquilibrium f a x e =
      ((∀ i, 0 ≤ x i ∧ x i + e i ≤ a i) ∧ ∑ i, e i = 0 ∧
        ∀ y d : V → ℝ, (∀ i, 0 ≤ y i ∧ y i + d i ≤ a i) → ∑ i, d i = 0 →
          ∑ i, f i (y i) ≤ ∑ i, f i (x i)) := by rfl

@[simp, grind =] lemma isStaticTradeSocialWelfareEquilibrium_iff {V : Type*} [Fintype V]
    {f : V → ℝ → ℝ} {a : V → ℝ} {x e : V → ℝ} :
    IsStaticTradeSocialWelfareEquilibrium f a x e ↔
      (∀ i, 0 ≤ x i ∧ x i + e i ≤ a i) ∧ ∑ i, e i = 0 ∧
        ∀ y d : V → ℝ, (∀ i, 0 ≤ y i ∧ y i + d i ≤ a i) → ∑ i, d i = 0 →
          ∑ i, f i (y i) ≤ ∑ i, f i (x i) := Iff.rfl

/-! ### Secant-slope and compactness helpers -/

private lemma concaveOn_secant_anti {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Ici 0) g) {a u v : ℝ}
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hua : u ≠ a) (hva : v ≠ a) (huv : u ≤ v) :
    (g v - g a) / (v - a) ≤ (g u - g a) / (u - a) := by
  have h := hg.neg.secant_mono ha hu hv hua hva huv
  simp only [Pi.neg_apply] at h; linear_combination h

private lemma concaveOn_rightSecant_anti {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Ici 0) g)
    {x₀ u v : ℝ} (hx₀ : 0 ≤ x₀) (hu : x₀ < u) (huv : u ≤ v) :
    (g v - g x₀) / (v - x₀) ≤ (g u - g x₀) / (u - x₀) :=
  concaveOn_secant_anti hg hx₀ (by linarith) (by linarith) (by linarith) (by linarith) huv

private lemma concaveOn_leftSecant_anti {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Ici 0) g)
    {z₁ z₂ x₀ : ℝ} (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂) (hz₂ : z₂ < x₀) :
    (g x₀ - g z₂) / (x₀ - z₂) ≤ (g x₀ - g z₁) / (x₀ - z₁) := by
  have h := concaveOn_secant_anti hg (by linarith) hz₁ (by linarith) (by linarith) (by linarith) hz
  have hswap (w : ℝ) : (g x₀ - g w) / (x₀ - w) = (g w - g x₀) / (w - x₀) := by
    rw [← neg_sub (g w) (g x₀), ← neg_sub w x₀, neg_div_neg_eq]
  rwa [hswap z₂, hswap z₁]

private lemma sum_twoPointReplace {V : Type*} [Fintype V] [DecidableEq V]
    (g : V → ℝ) {j k : V} (hjk : j ≠ k) (vj vk : ℝ) :
    (∑ m : V, if m = j then vj else if m = k then vk else g m) =
      ∑ m : V, g m + (vj - g j) + (vk - g k) := by
  have hpt (m : V) : (if m = j then vj else if m = k then vk else g m) =
      g m + (if m = j then vj - g j else 0) + (if m = k then vk - g k else 0) := by
    by_cases hmj : m = j
    · subst hmj; simp [hjk]
    · by_cases hmk : m = k
      · subst hmk; simp [hmj]
      · simp [hmj, hmk]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma sum_singleReplace {V : Type*} [Fintype V] [DecidableEq V]
    (g : V → ℝ) (j : V) (vj : ℝ) :
    (∑ m : V, if m = j then vj else g m) = ∑ m : V, g m + (vj - g j) := by
  have hpt (m : V) : (if m = j then vj else g m) = g m + (if m = j then vj - g j else 0) := by
    by_cases hmj : m = j
    · subst hmj; simp
    · simp [hmj]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma loadSocialWelfare_twoPoint_step {V : Type*} [Fintype V] {f : V → ℝ → ℝ} {a x : V → ℝ}
    (hx : IsStaticLoadSocialWelfareEquilibrium f a x) {j k : V} (hjk : j ≠ k) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ x k) :
    f j (x j + ε) - f j (x j) ≤ f k (x k) - f k (x k - ε) := by
  classical
  let y : V → ℝ := fun m ↦ if m = j then x j + ε else if m = k then x k - ε else x m
  have hy_nonneg (m : V) : 0 ≤ y m := by
    dsimp only [y]; split_ifs with hmj hmk
    · linarith [hx.1 j]
    · linarith
    · exact hx.1 m
  have hy_sum : ∑ m, y m = ∑ m, a m := by
    calc ∑ m, y m = ∑ m, x m + (x j + ε - x j) + (x k - ε - x k) :=
          sum_twoPointReplace x hjk (x j + ε) (x k - ε)
      _ = ∑ m, x m := by ring
      _ = ∑ m, a m := hx.2.1
  have hfy_eq : ∑ m, f m (y m) =
      ∑ m, f m (x m) + (f j (x j + ε) - f j (x j)) + (f k (x k - ε) - f k (x k)) := by
    have hmap (m : V) : f m (y m) =
        if m = j then f j (x j + ε) else if m = k then f k (x k - ε) else f m (x m) := by
      dsimp only [y]; split_ifs with hmj hmk
      · subst hmj; rfl
      · subst hmk; rfl
      · rfl
    simp_rw [hmap]
    exact sum_twoPointReplace (fun m ↦ f m (x m)) hjk (f j (x j + ε)) (f k (x k - ε))
  linarith [hx.2.2 y hy_nonneg hy_sum]

private lemma rightSlope_le_leftSlope_of_loadSocialWelfare {V : Type*} [Fintype V]
    {f : V → ℝ → ℝ} {a x : V → ℝ} (hf : ∀ i, ConcaveOn ℝ (Set.Ici 0) (f i))
    (hx : IsStaticLoadSocialWelfareEquilibrium f a x) {j k : V} {y z : ℝ} (hy : x j < y)
    (hz : 0 ≤ z) (hzx : z < x k) :
    (f j y - f j (x j)) / (y - x j) ≤ (f k (x k) - f k z) / (x k - z) := by
  classical
  rcases eq_or_ne j k with rfl | hjk
  · exact (hf j).slope_anti_adjacent hz (Set.mem_Ici.mpr (by linarith)) hzx hy
  · let ε : ℝ := min (y - x j) (x k - z)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hε_y : ε ≤ y - x j := min_le_left _ _
    have hε_z : ε ≤ x k - z := min_le_right _ _
    have h1 : (f j y - f j (x j)) / (y - x j) ≤ (f j (x j + ε) - f j (x j)) / ε := by
      simpa only [add_sub_cancel_left] using
        concaveOn_rightSecant_anti (hf j) (hx.1 j) (u := x j + ε) (v := y)
          (by linarith) (by linarith)
    have h2 : (f j (x j + ε) - f j (x j)) / ε ≤ (f k (x k) - f k (x k - ε)) / ε :=
      div_le_div_of_nonneg_right
        (loadSocialWelfare_twoPoint_step hx hjk hε_pos (by linarith)) hε_pos.le
    have h3 : (f k (x k) - f k (x k - ε)) / ε ≤ (f k (x k) - f k z) / (x k - z) := by
      simpa only [sub_sub_cancel] using
        concaveOn_leftSecant_anti (hf k) hz (z₂ := x k - ε) (x₀ := x k) (by linarith) (by linarith)
    exact (h1.trans h2).trans h3

private lemma exists_separatingSlope_of_loadSocialWelfare {V : Type*} [Fintype V]
    {f : V → ℝ → ℝ} {a x : V → ℝ} (hf : ∀ i, ConcaveOn ℝ (Set.Ici 0) (f i))
    (ha : 0 < ∑ i, a i) (hx : IsStaticLoadSocialWelfareEquilibrium f a x) :
    ∃ lam₀ : ℝ,
      (∀ j : V, ∀ y : ℝ, x j < y → (f j y - f j (x j)) / (y - x j) ≤ lam₀) ∧
      (∀ k : V, ∀ z : ℝ, 0 ≤ z → z < x k → lam₀ ≤ (f k (x k) - f k z) / (x k - z)) := by
  classical
  have hk₀_ex : ∃ k₀ : V, 0 < x k₀ := by
    by_contra! hle
    linarith [hx.2.1, Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ hle i]
  obtain ⟨k₀, hk₀⟩ := hk₀_ex
  have hV : (Finset.univ : Finset V).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
  let S : V → Set ℝ := fun j ↦ (fun y ↦ (f j y - f j (x j)) / (y - x j)) '' Set.Ioi (x j)
  have hS_ne (j : V) : (S j).Nonempty :=
    ⟨(f j (x j + 1) - f j (x j)) / ((x j + 1) - x j), x j + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩
  have hS_bdd (j : V) : BddAbove (S j) := by
    refine ⟨(f k₀ (x k₀) - f k₀ 0) / (x k₀ - 0), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact rightSlope_le_leftSlope_of_loadSocialWelfare hf hx hy le_rfl hk₀
  let R : V → ℝ := fun j ↦ sSup (S j)
  refine ⟨Finset.univ.sup' hV R, fun j y hy ↦ ?_, fun k z hz hzx ↦ ?_⟩
  · exact (le_csSup (hS_bdd j) ⟨y, hy, rfl⟩).trans (Finset.le_sup' R (Finset.mem_univ j))
  · refine Finset.sup'_le hV R fun j _ ↦ csSup_le (hS_ne j) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact rightSlope_le_leftSlope_of_loadSocialWelfare hf hx hy hz hzx

private lemma staticLoadPayoff_le_of_slope_bounds {V : Type*} {f : V → ℝ → ℝ} {a x : V → ℝ}
    {lam : ℝ} {i : V} (hR : ∀ y : ℝ, x i < y → (f i y - f i (x i)) / (y - x i) ≤ lam)
    (hL : ∀ z : ℝ, 0 ≤ z → z < x i → lam ≤ (f i (x i) - f i z) / (x i - z))
    {xi : ℝ} (hxi : 0 ≤ xi) :
    staticLoadPayoff f a lam i xi ≤ staticLoadPayoff f a lam i (x i) := by
  rcases lt_trichotomy xi (x i) with hlt | rfl | hgt
  · have h := (le_div_iff₀ (sub_pos.mpr hlt)).mp (hL xi hxi hlt)
    simp only [staticLoadPayoff_apply]; linarith
  · exact le_rfl
  · have h := (div_le_iff₀ (sub_pos.mpr hgt)).mp (hR xi hgt)
    simp only [staticLoadPayoff_apply]; linarith

private lemma exists_nonneg_loadCE_of_sum_eq_zero {V : Type*} [Fintype V] [Nonempty V]
    {f : V → ℝ → ℝ} {a : V → ℝ} (ha : ∑ i, a i = 0)
    (hM : ∀ i, ∃ M : ℝ, ∀ y > 0, f i y - f i 0 ≤ M * y) :
    ∃ lam : ℝ, 0 ≤ lam ∧ IsStaticLoadCompetitiveEquilibrium f a lam 0 := by
  classical
  choose M hM_spec using hM
  let lam : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty M)
  refine ⟨lam, le_max_left _ _, ⟨fun i ↦ ⟨le_rfl, fun xi hxi ↦ ?_⟩, by simp [ha]⟩⟩
  rcases eq_or_lt_of_le hxi with rfl | hxi_pos
  · exact le_rfl
  · have hMi : M i ≤ lam := (Finset.le_sup' M (Finset.mem_univ i)).trans (le_max_right _ _)
    have hbound := (hM_spec i xi hxi_pos).trans (mul_le_mul_of_nonneg_right hMi hxi_pos.le)
    simp only [staticLoadPayoff_apply, Pi.zero_apply]; linarith

private lemma isClosed_nonneg_orthant (V : Type*) : IsClosed {x : V → ℝ | ∀ i, 0 ≤ x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

private lemma exists_isMaxOn_sum_of_closed {V : Type*} [Fintype V]
    {f : V → ℝ → ℝ} (hf : ∀ i, ContinuousOn (f i) (Set.Ici 0)) {B : ℝ} {S : Set (V → ℝ)}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hS_bounds : ∀ x ∈ S, (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ B) :
    ∃ x ∈ S, ∀ y ∈ S, ∑ i, f i (y i) ≤ ∑ i, f i (x i) := by
  have hS_sub : S ⊆ Set.pi Set.univ fun _ ↦ Set.Icc 0 B := fun x hx i _ ↦
    ⟨(hS_bounds x hx).1 i,
      (Finset.single_le_sum (fun j _ ↦ (hS_bounds x hx).1 j) (Finset.mem_univ i)).trans
        (hS_bounds x hx).2⟩
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have hcont : ContinuousOn (fun x : V → ℝ ↦ ∑ i, f i (x i)) S :=
    continuousOn_finsetSum _ fun i _ ↦
      (hf i).comp (continuous_apply i).continuousOn fun x hx ↦ (hS_bounds x hx).1 i
  exact hS_compact.exists_isMaxOn hS_ne hcont

/-! ### Welfare theorems and price sign in MAS-SALD -/

/-- Every competitive equilibrium of the static load-decision model is a social welfare
equilibrium, without requiring concavity or regularity of the utility functions. -/
theorem isStaticLoadSocialWelfareEquilibrium_of_competitive {V : Type*} [Fintype V]
    {f : V → ℝ → ℝ} {a : V → ℝ} {lam : ℝ} {x : V → ℝ}
    (hce : IsStaticLoadCompetitiveEquilibrium f a lam x) :
    IsStaticLoadSocialWelfareEquilibrium f a x := by
  refine ⟨fun i ↦ (hce.1 i).1, hce.2, fun y hy_nonneg hy_sum ↦ ?_⟩
  have hsum_le :
      ∑ i, staticLoadPayoff f a lam i (y i) ≤ ∑ i, staticLoadPayoff f a lam i (x i) :=
    Finset.sum_le_sum fun i _ ↦ (hce.1 i).2 (y i) (hy_nonneg i)
  have hpay (z : V → ℝ) :
      ∑ i, staticLoadPayoff f a lam i (z i) = ∑ i, f i (z i) + lam * (∑ i, a i - ∑ i, z i) := by
    simp_rw [staticLoadPayoff_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
  rwa [hpay y, hpay x, hy_sum, hce.2, sub_self, mul_zero, add_zero, add_zero] at hsum_le

/-- Under concave utilities on `[0, ∞)` and strictly positive aggregate supply `0 < ∑ i, a i`,
every static load-decision social welfare equilibrium admits a supporting equilibrium price. -/
theorem exists_staticLoadCompetitiveEquilibrium_of_socialWelfare {V : Type*} [Fintype V]
    {f : V → ℝ → ℝ} {a : V → ℝ} {x : V → ℝ} (hf : ∀ i, ConcaveOn ℝ (Set.Ici 0) (f i))
    (ha : 0 < ∑ i, a i) (hx : IsStaticLoadSocialWelfareEquilibrium f a x) :
    ∃ lam : ℝ, IsStaticLoadCompetitiveEquilibrium f a lam x := by
  obtain ⟨lam, hR, hL⟩ := exists_separatingSlope_of_loadSocialWelfare hf ha hx
  exact ⟨lam, ⟨fun i ↦ ⟨hx.1 i, fun _ hxi ↦ staticLoadPayoff_le_of_slope_bounds (hR i) (hL i) hxi⟩,
    hx.2.1⟩⟩

/-- Equivalence between social welfare equilibria and competitively supportable allocations in the
static load-decision model under concave utilities on `[0, ∞)` and `0 < ∑ i, a i`. -/
theorem exists_staticLoadCompetitiveEquilibrium_iff_socialWelfare {V : Type*} [Fintype V]
    {f : V → ℝ → ℝ} {a : V → ℝ} {x : V → ℝ} (hf : ∀ i, ConcaveOn ℝ (Set.Ici 0) (f i))
    (ha : 0 < ∑ i, a i) :
    (∃ lam : ℝ, IsStaticLoadCompetitiveEquilibrium f a lam x) ↔
      IsStaticLoadSocialWelfareEquilibrium f a x :=
  ⟨fun ⟨_, hce⟩ ↦ isStaticLoadSocialWelfareEquilibrium_of_competitive hce,
    exists_staticLoadCompetitiveEquilibrium_of_socialWelfare hf ha⟩

/-- Under bounded right-hand secant slopes at `0`, every static load-decision social welfare
equilibrium over a nonempty finite agent set admits a competitive price even when `∑ i, a i = 0`. -/
theorem exists_staticLoadCompetitiveEquilibrium_of_socialWelfare_of_rightSlopeBounded
    {V : Type*} [Fintype V] [Nonempty V] {f : V → ℝ → ℝ} {a : V → ℝ} {x : V → ℝ}
    (hf : ∀ i, ConcaveOn ℝ (Set.Ici 0) (f i))
    (hM : ∀ i, ∃ M : ℝ, ∀ y > 0, f i y - f i 0 ≤ M * y)
    (hx : IsStaticLoadSocialWelfareEquilibrium f a x) :
    ∃ lam : ℝ, IsStaticLoadCompetitiveEquilibrium f a lam x := by
  have ha_nonneg : 0 ≤ ∑ i, a i := hx.2.1 ▸ Finset.sum_nonneg fun i _ ↦ hx.1 i
  rcases eq_or_lt_of_le ha_nonneg with ha_zero | ha_pos
  · have hx_eq : x = 0 := funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hx.1 j).mp (hx.2.1.trans ha_zero.symm) i
        (Finset.mem_univ i)
    obtain ⟨lam, _, hce⟩ := exists_nonneg_loadCE_of_sum_eq_zero ha_zero.symm hM
    exact ⟨lam, hx_eq ▸ hce⟩
  · exact exists_staticLoadCompetitiveEquilibrium_of_socialWelfare hf ha_pos hx

/-- Existence of a static load-decision social welfare equilibrium over a nonempty finite agent
set whenever `0 ≤ ∑ i, a i` and each utility `f i` is continuous on `[0, ∞)`. -/
theorem exists_staticLoadSocialWelfareEquilibrium {V : Type*} [Fintype V] [Nonempty V]
    {f : V → ℝ → ℝ} {a : V → ℝ} (hf : ∀ i, ContinuousOn (f i) (Set.Ici 0))
    (ha : 0 ≤ ∑ i, a i) : ∃ x : V → ℝ, IsStaticLoadSocialWelfareEquilibrium f a x := by
  classical
  let B : ℝ := ∑ i, a i
  let S : Set (V → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = B}
  have hS_closed : IsClosed S := (isClosed_nonneg_orthant V).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
  let i₀ : V := Classical.arbitrary V
  have hS_ne : S.Nonempty :=
    ⟨fun i ↦ if i = i₀ then B else 0, fun i ↦ by dsimp only; split_ifs <;> linarith, by simp [B]⟩
  obtain ⟨x, hxS, hx_max⟩ :=
    exists_isMaxOn_sum_of_closed hf hS_ne hS_closed fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  exact ⟨x, hxS.1, hxS.2, fun y hy_nonneg hy_sum ↦ hx_max y ⟨hy_nonneg, hy_sum⟩⟩

/-- Existence of a static load-decision competitive equilibrium `(lam, x)` when `0 < ∑ i, a i`
and each utility `f i` is continuous and concave on `[0, ∞)`. -/
theorem exists_staticLoadCompetitiveEquilibrium {V : Type*} [Fintype V]
    {f : V → ℝ → ℝ} {a : V → ℝ} (hf_cont : ∀ i, ContinuousOn (f i) (Set.Ici 0))
    (hf_conc : ∀ i, ConcaveOn ℝ (Set.Ici 0) (f i)) (ha : 0 < ∑ i, a i) :
    ∃ lam : ℝ, ∃ x : V → ℝ, IsStaticLoadCompetitiveEquilibrium f a lam x := by
  have hne : Nonempty V := by by_contra! hemp; simp at ha
  obtain ⟨x, hx⟩ := exists_staticLoadSocialWelfareEquilibrium hf_cont ha.le
  obtain ⟨lam, hce⟩ := exists_staticLoadCompetitiveEquilibrium_of_socialWelfare hf_conc ha hx
  exact ⟨lam, x, hce⟩

/-- If at least one agent has a nondecreasing utility on `[0, ∞)`, then any static load-decision
competitive equilibrium price is nonnegative. -/
theorem nonneg_price_of_staticLoadCompetitiveEquilibrium_of_monotoneOn
    {V : Type*} [Fintype V] {f : V → ℝ → ℝ} {a : V → ℝ} {lam : ℝ} {x : V → ℝ}
    (hce : IsStaticLoadCompetitiveEquilibrium f a lam x)
    (hm : ∃ m : V, MonotoneOn (f m) (Set.Ici 0)) : 0 ≤ lam := by
  obtain ⟨m, hm_mono⟩ := hm
  have hopt := (hce.1 m).2 (x m + 1) (by linarith [(hce.1 m).1])
  have hmono : f m (x m) ≤ f m (x m + 1) :=
    hm_mono (hce.1 m).1 (Set.mem_Ici.mpr (by linarith [(hce.1 m).1])) (by linarith)
  simp only [staticLoadPayoff_apply] at hopt; linarith

/-! ### Welfare theorems, bridge lemmas, and price sign in MAS-SALTD -/

/-- A static load-decision competitive equilibrium `(lam, x)` with `0 ≤ lam` induces a static
load-and-trading competitive equilibrium `(lam, x, fun i ↦ a i - x i)`. -/
theorem isStaticTradeCompetitiveEquilibrium_sub_of_load {V : Type*} [Fintype V]
    {f : V → ℝ → ℝ} {a : V → ℝ} {lam : ℝ} {x : V → ℝ} (hlam : 0 ≤ lam)
    (hce : IsStaticLoadCompetitiveEquilibrium f a lam x) :
    IsStaticTradeCompetitiveEquilibrium f a lam x (fun i ↦ a i - x i) := by
  refine ⟨fun i ↦ ⟨(hce.1 i).1, by linarith, fun xi ei hxi hxe ↦ ?_⟩, ?_⟩
  · have hload := (hce.1 i).2 xi hxi
    have hmul : lam * ei ≤ lam * (a i - xi) := mul_le_mul_of_nonneg_left (by linarith) hlam
    simp only [staticLoadPayoff_apply, staticTradePayoff_apply] at hload ⊢; linarith
  · simp [Finset.sum_sub_distrib, hce.2]

/-- Any static load-and-trading competitive equilibrium `(lam, x, fun i ↦ a i - x i)` restricts
to a static load-decision competitive equilibrium `(lam, x)`. -/
theorem isStaticLoadCompetitiveEquilibrium_of_trade_sub {V : Type*} [Fintype V]
    {f : V → ℝ → ℝ} {a : V → ℝ} {lam : ℝ} {x : V → ℝ}
    (hce : IsStaticTradeCompetitiveEquilibrium f a lam x (fun i ↦ a i - x i)) :
    IsStaticLoadCompetitiveEquilibrium f a lam x := by
  refine ⟨fun i ↦ ⟨(hce.1 i).1, fun xi hxi ↦ ?_⟩, ?_⟩
  · simpa only [staticTradePayoff_apply, staticLoadPayoff_apply] using
      (hce.1 i).2.2 xi (a i - xi) hxi (by linarith)
  · have hsum := hce.2
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hsum; exact hsum.symm

/-- Whenever total allocated load does not exceed total endowment (`∑ i, y i ≤ ∑ i, a i`) over a
nonempty finite agent set, there exists a zero-sum net trade vector `d` satisfying
`y i + d i ≤ a i` for every agent `i`. -/
lemma exists_balancedTrade_of_sum_le {V : Type*} [Fintype V] [Nonempty V]
    {a y : V → ℝ} (hy_sum : ∑ i, y i ≤ ∑ i, a i) :
    ∃ d : V → ℝ, (∀ i, y i + d i ≤ a i) ∧ ∑ i, d i = 0 := by
  let n : ℝ := Fintype.card V
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let δ : ℝ := ∑ k, a k - ∑ k, y k
  refine ⟨fun i ↦ (a i - y i) - δ / n, fun i ↦ ?_, ?_⟩
  · linarith [div_nonneg (sub_nonneg.mpr hy_sum) hn_pos.le]
  · calc ∑ i : V, ((a i - y i) - δ / n)
        = (∑ i : V, a i - ∑ i : V, y i) - ∑ _i : V, (δ / n) := by simp [Finset.sum_sub_distrib]
      _ = δ - n * (δ / n) := by simp [δ, n]
      _ = 0 := by rw [mul_div_cancel₀ _ hn_pos.ne', sub_self]

/-- Any feasible load-trade pair `(y, d)` with `y i + d i ≤ a i` and zero net trade
`∑ i, d i = 0` satisfies the aggregate load bound `∑ i, y i ≤ ∑ i, a i`. -/
lemma sum_le_of_trade_feasible {V : Type*} [Fintype V]
    {a y d : V → ℝ} (hyd : ∀ i, y i + d i ≤ a i) (hd : ∑ i, d i = 0) : ∑ i, y i ≤ ∑ i, a i := by
  have h1 : ∑ i, (y i + d i) ≤ ∑ i, a i := Finset.sum_le_sum fun i _ ↦ hyd i
  rwa [Finset.sum_add_distrib, hd, add_zero] at h1

private lemma tradeSocialWelfare_sum_le_opt {V : Type*} [Fintype V] [Nonempty V]
    {f : V → ℝ → ℝ} {a x e y : V → ℝ} (hswe : IsStaticTradeSocialWelfareEquilibrium f a x e)
    (hy_nonneg : ∀ i, 0 ≤ y i) (hy_sum : ∑ i, y i ≤ ∑ i, a i) :
    ∑ i, f i (y i) ≤ ∑ i, f i (x i) := by
  obtain ⟨d, hd_le, hd_sum⟩ := exists_balancedTrade_of_sum_le hy_sum
  exact hswe.2.2 y d (fun i ↦ ⟨hy_nonneg i, hd_le i⟩) hd_sum

private lemma tradeSocialWelfare_single_le {V : Type*} [Fintype V] [Nonempty V]
    {f : V → ℝ → ℝ} {a x e : V → ℝ} (hswe : IsStaticTradeSocialWelfareEquilibrium f a x e)
    (i : V) {v : ℝ} (hv : 0 ≤ v) (hsum : ∑ m, x m + (v - x i) ≤ ∑ m, a m) :
    f i v ≤ f i (x i) := by
  classical
  let y : V → ℝ := fun m ↦ if m = i then v else x m
  have hy_nonneg (m : V) : 0 ≤ y m := by
    dsimp only [y]; split_ifs with hmi
    · exact hv
    · exact (hswe.1 m).1
  have hy_sum : ∑ m, y m ≤ ∑ m, a m := by dsimp only [y]; linarith [sum_singleReplace x i v]
  have hfy : ∑ m, f m (y m) = ∑ m, f m (x m) + (f i v - f i (x i)) := by
    have hmap (m : V) : f m (y m) = if m = i then f i v else f m (x m) := by
      dsimp only [y]; split_ifs with hmi
      · subst hmi; rfl
      · rfl
    simp_rw [hmap]; exact sum_singleReplace (fun m ↦ f m (x m)) i (f i v)
  linarith [tradeSocialWelfare_sum_le_opt hswe hy_nonneg hy_sum]

/-- Every competitive equilibrium of the static load-and-trading model is a social welfare
equilibrium, without requiring concavity or regularity of the utility functions. -/
theorem isStaticTradeSocialWelfareEquilibrium_of_competitive {V : Type*} [Fintype V]
    {f : V → ℝ → ℝ} {a : V → ℝ} {lam : ℝ} {x e : V → ℝ}
    (hce : IsStaticTradeCompetitiveEquilibrium f a lam x e) :
    IsStaticTradeSocialWelfareEquilibrium f a x e := by
  refine ⟨fun i ↦ ⟨(hce.1 i).1, (hce.1 i).2.1⟩, hce.2, fun y d hyd hd_sum ↦ ?_⟩
  have hsum_le :
      ∑ i, staticTradePayoff f lam i (y i) (d i) ≤ ∑ i, staticTradePayoff f lam i (x i) (e i) :=
    Finset.sum_le_sum fun i _ ↦ (hce.1 i).2.2 (y i) (d i) (hyd i).1 (hyd i).2
  have hpay (z w : V → ℝ) :
      ∑ i, staticTradePayoff f lam i (z i) (w i) = ∑ i, f i (z i) + lam * ∑ i, w i := by
    simp_rw [staticTradePayoff_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  rwa [hpay y d, hpay x e, hd_sum, hce.2, mul_zero, add_zero, add_zero] at hsum_le

/-- Under concave utilities on `[0, ∞)` and `0 < ∑ i, a i`, every static load-and-trading social
welfare equilibrium `(x, e)` admits a supporting competitive equilibrium price `lam : ℝ`. -/
theorem exists_staticTradeCompetitiveEquilibrium_of_socialWelfare {V : Type*} [Fintype V]
    {f : V → ℝ → ℝ} {a : V → ℝ} {x e : V → ℝ} (hf : ∀ i, ConcaveOn ℝ (Set.Ici 0) (f i))
    (ha : 0 < ∑ i, a i) (hswe : IsStaticTradeSocialWelfareEquilibrium f a x e) :
    ∃ lam : ℝ, IsStaticTradeCompetitiveEquilibrium f a lam x e := by
  classical
  have hne : Nonempty V := by by_contra! hemp; simp at ha
  have hx_sum_le : ∑ i, x i ≤ ∑ i, a i :=
    sum_le_of_trade_feasible (fun i ↦ (hswe.1 i).2) hswe.2.1
  rcases lt_or_eq_of_le hx_sum_le with hx_lt | hx_eq
  · refine ⟨0, ⟨fun i ↦ ⟨(hswe.1 i).1, (hswe.1 i).2, fun xi ei hxi _ ↦ ?_⟩, hswe.2.1⟩⟩
    simp only [staticTradePayoff_apply, zero_mul, add_zero]
    rcases le_or_gt xi (x i) with hle | hgt
    · exact tradeSocialWelfare_single_le hswe i hxi (by linarith)
    · let δ : ℝ := ∑ m, a m - ∑ m, x m
      let ε : ℝ := min δ (xi - x i)
      have hε_pos : 0 < ε := lt_min (sub_pos.mpr hx_lt) (sub_pos.mpr hgt)
      have hε_δ : ε ≤ δ := min_le_left _ _
      have hε_xi : x i + ε ≤ xi := by linarith [min_le_right δ (xi - x i)]
      have hstep_nonpos : f i (x i + ε) - f i (x i) ≤ 0 := by
        linarith [tradeSocialWelfare_single_le hswe i (v := x i + ε)
          (by linarith [(hswe.1 i).1]) (by linarith)]
      have hsec := concaveOn_rightSecant_anti (hf i) (hswe.1 i).1
        (u := x i + ε) (v := xi) (by linarith) hε_xi
      rw [add_sub_cancel_left] at hsec
      have hdiv_nonpos : (f i xi - f i (x i)) / (xi - x i) ≤ 0 :=
        hsec.trans (div_nonpos_of_nonpos_of_nonneg hstep_nonpos hε_pos.le)
      linarith [(div_le_iff₀ (sub_pos.mpr hgt)).mp hdiv_nonpos]
  · have hload_swe : IsStaticLoadSocialWelfareEquilibrium f a x :=
      ⟨fun i ↦ (hswe.1 i).1, hx_eq, fun y hy_nonneg hy_sum ↦
        tradeSocialWelfare_sum_le_opt hswe hy_nonneg hy_sum.le⟩
    obtain ⟨lam₀, hR, hL⟩ := exists_separatingSlope_of_loadSocialWelfare hf ha hload_swe
    let lam : ℝ := max 0 lam₀
    have hload_ce : IsStaticLoadCompetitiveEquilibrium f a lam x := by
      refine ⟨fun i ↦ ⟨(hswe.1 i).1, fun xi hxi ↦ ?_⟩, hx_eq⟩
      refine staticLoadPayoff_le_of_slope_bounds
        (fun y hy ↦ (hR i y hy).trans (le_max_right 0 lam₀))
        (fun z hz hzx ↦ max_le ?_ (hL i z hz hzx)) hxi
      have hf_le : f i z ≤ f i (x i) :=
        tradeSocialWelfare_single_le hswe i hz (by linarith [hx_sum_le])
      exact div_nonneg (sub_nonneg.mpr hf_le) (sub_pos.mpr hzx).le
    have he_eq : e = fun i ↦ a i - x i := by
      funext i
      have hsum_xe : ∑ m, (x m + e m) = ∑ m, a m := by
        rw [Finset.sum_add_distrib, hx_eq, hswe.2.1, add_zero]
      linarith [(Finset.sum_eq_sum_iff_of_le fun m _ ↦ (hswe.1 m).2).mp hsum_xe i
        (Finset.mem_univ i)]
    rw [he_eq]
    exact ⟨lam, isStaticTradeCompetitiveEquilibrium_sub_of_load (le_max_left 0 lam₀) hload_ce⟩

/-- Equivalence between social welfare equilibria and competitively supportable load-trade pairs in
the static load-and-trading model under concave utilities on `[0, ∞)` and `0 < ∑ i, a i`. -/
theorem exists_staticTradeCompetitiveEquilibrium_iff_socialWelfare {V : Type*} [Fintype V]
    {f : V → ℝ → ℝ} {a : V → ℝ} {x e : V → ℝ} (hf : ∀ i, ConcaveOn ℝ (Set.Ici 0) (f i))
    (ha : 0 < ∑ i, a i) :
    (∃ lam : ℝ, IsStaticTradeCompetitiveEquilibrium f a lam x e) ↔
      IsStaticTradeSocialWelfareEquilibrium f a x e :=
  ⟨fun ⟨_, hce⟩ ↦ isStaticTradeSocialWelfareEquilibrium_of_competitive hce,
    exists_staticTradeCompetitiveEquilibrium_of_socialWelfare hf ha⟩

/-- Under bounded right-hand secant slopes at `0`, every static load-and-trading social welfare
equilibrium over a nonempty finite agent set admits a competitive price even when `∑ i, a i = 0`. -/
theorem exists_staticTradeCompetitiveEquilibrium_of_socialWelfare_of_rightSlopeBounded
    {V : Type*} [Fintype V] [Nonempty V] {f : V → ℝ → ℝ} {a : V → ℝ} {x e : V → ℝ}
    (hf : ∀ i, ConcaveOn ℝ (Set.Ici 0) (f i))
    (hM : ∀ i, ∃ M : ℝ, ∀ y > 0, f i y - f i 0 ≤ M * y)
    (hswe : IsStaticTradeSocialWelfareEquilibrium f a x e) :
    ∃ lam : ℝ, IsStaticTradeCompetitiveEquilibrium f a lam x e := by
  have hx_nonneg : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ ↦ (hswe.1 i).1
  have hx_le_a : ∑ i, x i ≤ ∑ i, a i :=
    sum_le_of_trade_feasible (fun i ↦ (hswe.1 i).2) hswe.2.1
  rcases eq_or_lt_of_le (hx_nonneg.trans hx_le_a) with ha_zero | ha_pos
  · have hsum_x : ∑ i, x i = 0 := le_antisymm (hx_le_a.trans ha_zero.symm.le) hx_nonneg
    have hx_zero (i : V) : x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hswe.1 j).1).mp hsum_x i (Finset.mem_univ i)
    have he_eq : e = fun i ↦ a i - (0 : V → ℝ) i := funext fun i ↦ by
      have he_le (m : V) : e m ≤ a m := by linarith [(hswe.1 m).2, hx_zero m]
      simpa using (Finset.sum_eq_sum_iff_of_le fun m _ ↦ he_le m).mp (hswe.2.1.trans ha_zero) i
        (Finset.mem_univ i)
    obtain ⟨lam, hlam, hce⟩ := exists_nonneg_loadCE_of_sum_eq_zero ha_zero.symm hM
    rw [funext hx_zero, he_eq]
    exact ⟨lam, isStaticTradeCompetitiveEquilibrium_sub_of_load hlam hce⟩
  · exact exists_staticTradeCompetitiveEquilibrium_of_socialWelfare hf ha_pos hswe

/-- Existence of a static load-and-trading social welfare equilibrium `(x, e)` over a nonempty
finite agent set whenever `0 ≤ ∑ i, a i` and each utility `f i` is continuous on `[0, ∞)`. -/
theorem exists_staticTradeSocialWelfareEquilibrium {V : Type*} [Fintype V] [Nonempty V]
    {f : V → ℝ → ℝ} {a : V → ℝ} (hf : ∀ i, ContinuousOn (f i) (Set.Ici 0))
    (ha : 0 ≤ ∑ i, a i) : ∃ x e : V → ℝ, IsStaticTradeSocialWelfareEquilibrium f a x e := by
  let B : ℝ := ∑ i, a i
  let S : Set (V → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ B}
  have hS_closed : IsClosed S := (isClosed_nonneg_orthant V).inter
    (isClosed_le (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
  have hS_ne : S.Nonempty := ⟨0, fun _ ↦ le_rfl, by simpa [B] using ha⟩
  obtain ⟨x, hxS, hx_max⟩ := exists_isMaxOn_sum_of_closed hf hS_ne hS_closed fun _ hx ↦ hx
  obtain ⟨e, he_le, he_sum⟩ := exists_balancedTrade_of_sum_le hxS.2
  exact ⟨x, e, fun i ↦ ⟨hxS.1 i, he_le i⟩, he_sum, fun y d hyd hd_sum ↦
    hx_max y ⟨fun i ↦ (hyd i).1, sum_le_of_trade_feasible (fun i ↦ (hyd i).2) hd_sum⟩⟩

/-- Existence of a static load-and-trading competitive equilibrium `(lam, x, e)` when
`0 < ∑ i, a i` and each utility `f i` is continuous and concave on `[0, ∞)`. -/
theorem exists_staticTradeCompetitiveEquilibrium {V : Type*} [Fintype V]
    {f : V → ℝ → ℝ} {a : V → ℝ} (hf_cont : ∀ i, ContinuousOn (f i) (Set.Ici 0))
    (hf_conc : ∀ i, ConcaveOn ℝ (Set.Ici 0) (f i)) (ha : 0 < ∑ i, a i) :
    ∃ lam : ℝ, ∃ x e : V → ℝ, IsStaticTradeCompetitiveEquilibrium f a lam x e := by
  have hne : Nonempty V := by by_contra! hemp; simp at ha
  obtain ⟨x, e, hswe⟩ := exists_staticTradeSocialWelfareEquilibrium hf_cont ha.le
  obtain ⟨lam, hce⟩ := exists_staticTradeCompetitiveEquilibrium_of_socialWelfare hf_conc ha hswe
  exact ⟨lam, x, e, hce⟩

/-- Over a nonempty finite agent set, every static load-and-trading competitive equilibrium price
is nonnegative, without requiring concavity or monotonicity of the utilities. -/
theorem nonneg_price_of_staticTradeCompetitiveEquilibrium {V : Type*} [Fintype V] [Nonempty V]
    {f : V → ℝ → ℝ} {a : V → ℝ} {lam : ℝ} {x e : V → ℝ}
    (hce : IsStaticTradeCompetitiveEquilibrium f a lam x e) : 0 ≤ lam := by
  obtain ⟨i⟩ := ‹Nonempty V›
  have hopt := (hce.1 i).2.2 (x i) (e i - 1) (hce.1 i).1 (by linarith [(hce.1 i).2.1])
  simp only [staticTradePayoff_apply] at hopt; linarith

end Papers.arxiv_2103_12911

end
