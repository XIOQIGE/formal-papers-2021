/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Lukoťka, "Circular flow number of
   Goldberg snarks", arXiv:2109.02921, https://arxiv.org/abs/2109.02921, DOI:
   https://doi.org/10.1016/j.disc.2023.113792. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02921.GoldbergGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit `(4 + 1 / (k + 1))`-Flow on `G_{2k+1}`, `Claim 1`, and `Claim 8`

This module constructs an explicit circular nowhere-zero `(4 + 1 / (k + 1))`-flow on `G_{2k+1}`
(proving `φ(G_{2k+1}) ≤ 4 + 1 / (k + 1)` and `φ(H_{2k+1}) ≤ 4 + 1 / (k + 1)`), proves the `V₄`-flow
parity obstruction on `H_{2k+1}`, establishes **`Claim 1`** (`4 < φ(H_{2k+1})`), and
deduces **`Claim 8`** (`∂(S) ≥ 4k + 9` for every optimal cut `S ⊑ H_{2k+1}`
when `φ(b) < 4 + 1 / (k + 1)`).

## Source correspondence (`goldberg.tex`)

* `L78`: `hasCircularFlow_goldbergSnark`, `circularFlowNumber_goldbergSnark_le`,
  `hasCircularFlow_reducedGoldbergGraph`,
  `circularFlowNumber_reducedGoldbergGraph_le_goldbergSnark`.
* `Claim 1` (`L172-186`): `not_isNowhereZeroFlow_fin2_zmod2_reducedGoldbergGraph`,
  `four_lt_circularFlowNumber_reducedGoldbergGraph`,
  `four_lt_valuationFlowNumber_of_reducedGoldbergGraph`.
* `Claim 8` (`L238-241`): `ncard_edgeCut_ge_four_mul_add_nine`.
-/

public section

namespace Papers.arxiv_2109_02921

open Finset Set Graph
open scoped Graph

/-! ### Constructive Circular `(4 + 1 / (k + 1))`-Flow on `G_{2k+1}` -/

section UpperBoundFlow

private theorem zmod_pred_val_zero (k : ℕ) :
    ((0 : ZMod (2 * k + 1)) - 1).val = 2 * k := by
  have h1 : (0 : ZMod (2 * k + 1)) - 1 = ((2 * k : ℕ) : ZMod (2 * k + 1)) := by
    rw [zero_sub, neg_eq_iff_add_eq_zero]
    have hz : ((1 + 2 * k : ℕ) : ZMod (2 * k + 1)) = 0 := by
      rw [Nat.add_comm 1 (2 * k)]
      exact ZMod.natCast_self (2 * k + 1)
    exact_mod_cast hz
  rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private theorem zmod_pred_val_pos {k : ℕ} {i : ZMod (2 * k + 1)} (hi : 0 < i.val) :
    (i - 1).val = i.val - 1 := by
  have hcast : ((i.val - 1 : ℕ) : ZMod (2 * k + 1)) = i - 1 := by
    rw [Nat.cast_sub hi, Nat.cast_one, ZMod.natCast_zmod_val]
  have hlt : i.val - 1 < 2 * k + 1 := lt_of_le_of_lt (Nat.sub_le _ _) i.val_lt
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private def hFlowN (k m : ℕ) : ℤ :=
  if m = 0 then (k : ℤ) + 1
  else if m = 1 then 2 * k + 2
  else if m % 2 = 0 then 3 * k + 4 - (m / 2 : ℤ)
  else 2 * k + 2 - (m / 2 : ℤ)

private def uFlowN (k m : ℕ) : ℤ :=
  if m = 0 then 2 * k + 3
  else if m = 1 then 2 * k + 3
  else if m % 2 = 0 then 2 * k + 3 + (m / 2 : ℤ)
  else 3 * k + 4

private def lFlowN (k m : ℕ) : ℤ :=
  if m = 0 then 3 * k + 4
  else if m = 1 then 2 * k + 3
  else if m % 2 = 0 then (k : ℤ) + 1
  else (k : ℤ) + 2 + (m / 2 : ℤ)

private def pFlowN (k m : ℕ) : ℤ :=
  if m = 0 then (k : ℤ) + 2
  else if m = 1 then -(2 * k + 3)
  else if m % 2 = 0 then -(3 * k + 4)
  else -(3 * k + 3 - (m / 2 : ℤ))

private def qFlowN (k m : ℕ) : ℤ :=
  if m = 0 then -(2 * k + 4)
  else if m = 1 then -((k : ℤ) + 1)
  else if m % 2 = 0 then 2 * k + 2
  else (k : ℤ) + 1

private theorem hFlowN_add_uFlowN_add_lFlowN (k m : ℕ) :
    hFlowN k m + uFlowN k m + lFlowN k m = 6 * (k : ℤ) + 8 := by
  unfold hFlowN uFlowN lFlowN
  split_ifs <;> ring

private def hFlow (k : ℕ) (i : ZMod (2 * k + 1)) : ℤ := hFlowN k i.val
private def uFlow (k : ℕ) (i : ZMod (2 * k + 1)) : ℤ := uFlowN k i.val
private def lFlow (k : ℕ) (i : ZMod (2 * k + 1)) : ℤ := lFlowN k i.val
private def pFlow (k : ℕ) (i : ZMod (2 * k + 1)) : ℤ := pFlowN k i.val
private def qFlow (k : ℕ) (i : ZMod (2 * k + 1)) : ℤ := qFlowN k i.val
private def dFlow (k : ℕ) (i : ZMod (2 * k + 1)) : ℤ := hFlow k i - hFlow k (i - 1)

/-- Explicit integer flow on `G_{2k+1}` with edge magnitudes in `[k + 1, 3k + 4]`. -/
def goldbergUpperFlow {k : ℕ} (e : E(goldbergSnark k)) : ℤ :=
  match e.1 with
  | (.ab, i) => uFlow k i + pFlow k i + qFlow k i
  | (.ba, i) => uFlow k i
  | (.ae, i) => uFlow k (i - 1) - uFlow k i - pFlow k i - qFlow k i
  | (.bc, i) => pFlow k i + qFlow k i
  | (.cd, i) => qFlow k i
  | (.de, i) => qFlow k i - dFlow k i
  | (.cf, i) => pFlow k i
  | (.eg, i) => lFlow k i - lFlow k (i - 1) - pFlow k i
  | (.fg, i) => lFlow k (i - 1) + pFlow k i
  | (.gf, i) => lFlow k i
  | (.dh, i) => dFlow k i
  | (.hh, i) => hFlow k i

private theorem goldbergOrient_boundary_eq {k : ℕ} {A : Type*} [AddCommGroup A]
    (F : E(goldbergSnark k) → A) (v : GoldbergVertex k) :
    (goldbergOrient k).boundary F ⟨v, by simp⟩ =
      let Gv (s : GoldbergEdgeSlot) (j : ZMod (2 * k + 1)) : A := F ⟨(s, j), by simp⟩
      match v with
      | .block .a i => Gv .ba (i - 1) - (Gv .ab i + Gv .ae i)
      | .block .b i => Gv .ab i - (Gv .ba i + Gv .bc i)
      | .block .c i => Gv .bc i - (Gv .cd i + Gv .cf i)
      | .block .d i => Gv .cd i - (Gv .de i + Gv .dh i)
      | .block .e i => Gv .ae i + Gv .de i - Gv .eg i
      | .block .f i => Gv .cf i + Gv .gf (i - 1) - Gv .fg i
      | .block .g i => Gv .eg i + Gv .fg i - Gv .gf i
      | .hub i => Gv .dh i + Gv .hh (i - 1) - Gv .hh i := by
  classical
  have hsum (q : E(goldbergSnark k) → V(goldbergSnark k)) :
      (∑ e : E(goldbergSnark k) with q e = ⟨v, by simp⟩, F e) =
        ∑ s : GoldbergEdgeSlot, ∑ j : ZMod (2 * k + 1),
          if (q ⟨(s, j), by simp⟩).1 = v then F ⟨(s, j), by simp⟩ else 0 := by
    rw [Finset.sum_filter]
    let eEquiv : E(goldbergSnark k) ≃ GoldbergEdge k :=
      { toFun := fun e ↦ e.1
        invFun := fun e ↦ ⟨e, by simp⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have heq : (∑ e : E(goldbergSnark k),
          if q e = ⟨v, by simp⟩ then F e else 0) =
        ∑ e : GoldbergEdge k,
          if (q ⟨e, by simp⟩).1 = v then F ⟨e, by simp⟩ else 0 := by
      refine Fintype.sum_equiv eEquiv
        (fun e ↦ if q e = ⟨v, by simp⟩ then F e else 0)
        (fun e ↦ if (q ⟨e, by simp⟩).1 = v then F ⟨e, by simp⟩ else 0) fun e ↦ ?_
      simp [eEquiv, Subtype.ext_iff]
    rw [heq, Fintype.sum_prod_type]
  rw [(goldbergOrient k).boundary_eq_sum, hsum, hsum]
  simp only [goldbergOrient_head, goldbergOrient_tail]
  have huniv : (Finset.univ : Finset GoldbergEdgeSlot) =
      {.ab, .ba, .ae, .bc, .cd, .de, .cf, .eg, .fg, .gf, .dh, .hh} := by decide
  have hsum_slot : ∀ f : GoldbergEdgeSlot → A,
      (∑ s : GoldbergEdgeSlot, f s) =
        f .ab + f .ba + f .ae + f .bc + f .cd + f .de +
          f .cf + f .eg + f .fg + f .gf + f .dh + f .hh := fun f ↦ by
    rw [huniv]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    abel
  have hite_id (g : ZMod (2 * k + 1) → A) (j0 : ZMod (2 * k + 1)) :
      (∑ j : ZMod (2 * k + 1), if j = j0 then g j else 0) = g j0 := by
    simp [Finset.sum_ite_eq']
  have hite_succ (g : ZMod (2 * k + 1) → A) (j0 : ZMod (2 * k + 1)) :
      (∑ j : ZMod (2 * k + 1), if j + 1 = j0 then g j else 0) = g (j0 - 1) := by
    have hiff (j : ZMod (2 * k + 1)) : (j + 1 = j0) ↔ (j = j0 - 1) :=
      ⟨fun h ↦ eq_sub_of_add_eq h, fun h ↦ by rw [h, sub_add_cancel]⟩
    simp_rw [hiff]
    simp [Finset.sum_ite_eq']
  rcases v with ⟨s, i⟩ | i
  · cases s <;>
      simp [hsum_slot, hite_id, hite_succ]
  · simp [hsum_slot, hite_id, hite_succ]

theorem isFlow_goldbergUpperFlow (k : ℕ) :
    (goldbergOrient k).IsFlow (fun e ↦ (goldbergUpperFlow e : ℝ)) := by
  have hZ : (goldbergOrient k).IsFlow (goldbergUpperFlow (k := k)) := by
    rw [Orientation.isFlow_def]
    intro ⟨v, _⟩
    rw [goldbergOrient_boundary_eq]
    have hbal (i : ZMod (2 * k + 1)) :
        dFlow k i = uFlow k (i - 1) + lFlow k (i - 1) - uFlow k i - lFlow k i := by
      unfold dFlow hFlow uFlow lFlow
      have h1 := hFlowN_add_uFlowN_add_lFlowN k i.val
      have h2 := hFlowN_add_uFlowN_add_lFlowN k (i - 1).val
      omega
    rcases v with ⟨s, i⟩ | i
    · cases s
      · dsimp only [goldbergUpperFlow]; ring
      · dsimp only [goldbergUpperFlow]; ring
      · dsimp only [goldbergUpperFlow]; ring
      · dsimp only [goldbergUpperFlow]; ring
      · dsimp only [goldbergUpperFlow]; have := hbal i; linarith
      · dsimp only [goldbergUpperFlow]; ring
      · dsimp only [goldbergUpperFlow]; ring
    · dsimp only [goldbergUpperFlow, dFlow]; ring
  exact hZ.map (Int.castAddHom ℝ)

private theorem abs_goldbergUpperFlow_mem_Icc {k : ℕ} (hk : 1 ≤ k)
    (e : E(goldbergSnark k)) :
    (k : ℤ) + 1 ≤ |goldbergUpperFlow e| ∧ |goldbergUpperFlow e| ≤ 3 * k + 4 := by
  have hkZ : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have in_rng (x : ℤ) : ((k : ℤ) + 1 ≤ x ∧ x ≤ 3 * k + 4) ∨
      (-(3 * k + 4) ≤ x ∧ x ≤ -((k : ℤ) + 1)) →
      (k : ℤ) + 1 ≤ |x| ∧ |x| ≤ 3 * k + 4 := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [rw [abs_of_nonneg (by omega)]; rw [abs_of_neg (by omega)]] <;>
      omega
  have hN_bounds (m : ℕ) (hm : m < 2 * k + 1) :
      ((k : ℤ) + 1 ≤ hFlowN k m ∧ hFlowN k m ≤ 3 * k + 4) ∧
      ((k : ℤ) + 1 ≤ uFlowN k m ∧ uFlowN k m ≤ 3 * k + 4) ∧
      ((k : ℤ) + 1 ≤ lFlowN k m ∧ lFlowN k m ≤ 3 * k + 4) := by
    unfold hFlowN uFlowN lFlowN
    split_ifs with h0 h1 hev <;> omega
  have hblock (i : ZMod (2 * k + 1)) :
      let d := hFlowN k i.val - hFlowN k (i - 1).val
      let ab := uFlowN k i.val + pFlowN k i.val + qFlowN k i.val
      let ae := uFlowN k (i - 1).val - uFlowN k i.val - pFlowN k i.val - qFlowN k i.val
      let bc := pFlowN k i.val + qFlowN k i.val
      let cd := qFlowN k i.val
      let de := qFlowN k i.val - d
      let cf := pFlowN k i.val
      let eg := lFlowN k i.val - lFlowN k (i - 1).val - pFlowN k i.val
      let fg := lFlowN k (i - 1).val + pFlowN k i.val
      ((k : ℤ) + 1 ≤ |d| ∧ |d| ≤ 3 * k + 4) ∧
      ((k : ℤ) + 1 ≤ |ab| ∧ |ab| ≤ 3 * k + 4) ∧
      ((k : ℤ) + 1 ≤ |ae| ∧ |ae| ≤ 3 * k + 4) ∧
      ((k : ℤ) + 1 ≤ |bc| ∧ |bc| ≤ 3 * k + 4) ∧
      ((k : ℤ) + 1 ≤ |cd| ∧ |cd| ≤ 3 * k + 4) ∧
      ((k : ℤ) + 1 ≤ |de| ∧ |de| ≤ 3 * k + 4) ∧
      ((k : ℤ) + 1 ≤ |cf| ∧ |cf| ≤ 3 * k + 4) ∧
      ((k : ℤ) + 1 ≤ |eg| ∧ |eg| ≤ 3 * k + 4) ∧
      ((k : ℤ) + 1 ≤ |fg| ∧ |fg| ≤ 3 * k + 4) := by
    have hi_lt : i.val < 2 * k + 1 := i.val_lt
    by_cases h0 : i.val = 0
    · have hp : (i - 1).val = 2 * k := by
        have hi0 : i = 0 := by rw [← ZMod.natCast_zmod_val i, h0, Nat.cast_zero]
        rw [hi0, zmod_pred_val_zero]
      unfold hFlowN uFlowN lFlowN pFlowN qFlowN
      rw [h0, hp]
      have h2k0 : 2 * k ≠ 0 := by omega
      have h2k1 : 2 * k ≠ 1 := by omega
      have h2kev : (2 * k) % 2 = 0 := by omega
      simp only [↓reduceIte, h2k0, h2k1, h2kev]
      refine ⟨in_rng _ (.inr (by omega)), in_rng _ (.inl (by omega)),
        in_rng _ (.inl (by omega)), in_rng _ (.inr (by omega)),
        in_rng _ (.inr (by omega)), in_rng _ (.inr (by omega)),
        in_rng _ (.inl (by omega)), in_rng _ (.inl (by omega)),
        in_rng _ (.inl (by omega))⟩
    · have hp : (i - 1).val = i.val - 1 := zmod_pred_val_pos (Nat.pos_of_ne_zero h0)
      by_cases h1 : i.val = 1
      · have hp0 : (i - 1).val = 0 := by omega
        unfold hFlowN uFlowN lFlowN pFlowN qFlowN
        rw [h1, hp0]
        simp only [one_ne_zero, ↓reduceIte]
        refine ⟨in_rng _ (.inl (by omega)), in_rng _ (.inr (by omega)),
          in_rng _ (.inl (by omega)), in_rng _ (.inr (by omega)),
          in_rng _ (.inr (by omega)), in_rng _ (.inr (by omega)),
          in_rng _ (.inr (by omega)), in_rng _ (.inl (by omega)),
          in_rng _ (.inl (by omega))⟩
      · by_cases hev : i.val % 2 = 0
        · have hge2 : 2 ≤ i.val := by omega
          by_cases h2 : i.val = 2
          · have hp1 : (i - 1).val = 1 := by omega
            unfold hFlowN uFlowN lFlowN pFlowN qFlowN
            rw [h2, hp1]
            norm_num
            refine ⟨in_rng _ (.inl (by omega)), in_rng _ (.inl (by omega)),
              in_rng _ (.inl (by omega)), in_rng _ (.inr (by omega)),
              in_rng _ (.inl (by omega)), in_rng _ (.inl (by omega)),
              in_rng _ (.inr (by omega)), in_rng _ (.inl (by omega)),
              in_rng _ (.inr (by omega))⟩
          · have hp_ge3 : 3 ≤ (i - 1).val := by omega
            have hp_odd : (i - 1).val % 2 = 1 := by omega
            have hp_div : (i - 1).val / 2 + 1 = i.val / 2 := by omega
            unfold hFlowN uFlowN lFlowN pFlowN qFlowN
            have hne0' : (i - 1).val ≠ 0 := by omega
            have hne1' : (i - 1).val ≠ 1 := by omega
            have hneev' : (i - 1).val % 2 ≠ 0 := by omega
            simp only [h0, h1, ↓reduceIte, hev, hne0', hne1', hneev']
            have hdiv_ge2 : 2 ≤ i.val / 2 := by omega
            have hdiv_le : i.val / 2 ≤ k := by omega
            refine ⟨in_rng _ (.inl (by omega)), in_rng _ (.inl (by omega)),
              in_rng _ (.inl (by omega)), in_rng _ (.inr (by omega)),
              in_rng _ (.inl (by omega)), in_rng _ (.inl (by omega)),
              in_rng _ (.inr (by omega)), in_rng _ (.inl (by omega)),
              in_rng _ (.inr (by omega))⟩
        · have hp_ge2 : 2 ≤ (i - 1).val := by omega
          have hp_ev : (i - 1).val % 2 = 0 := by omega
          have hp_div : (i - 1).val / 2 = i.val / 2 := by omega
          unfold hFlowN uFlowN lFlowN pFlowN qFlowN
          have hne0' : (i - 1).val ≠ 0 := by omega
          have hne1' : (i - 1).val ≠ 1 := by omega
          simp only [h0, h1, ↓reduceIte, hev, hne0', hne1', hp_ev]
          have hdiv_ge1 : 1 ≤ i.val / 2 := by omega
          have hdiv_le : i.val / 2 ≤ k - 1 := by omega
          refine ⟨in_rng _ (.inr (by omega)), in_rng _ (.inl (by omega)),
            in_rng _ (.inl (by omega)), in_rng _ (.inr (by omega)),
            in_rng _ (.inl (by omega)), in_rng _ (.inl (by omega)),
            in_rng _ (.inr (by omega)), in_rng _ (.inl (by omega)),
            in_rng _ (.inr (by omega))⟩
  rcases e with ⟨⟨es, i⟩, _⟩
  obtain ⟨hd, hab, hae, hbc, hcd, hde, hcf, heg, hfg⟩ := hblock i
  obtain ⟨hh, hu, hl⟩ := hN_bounds i.val i.val_lt
  cases es <;> dsimp only [goldbergUpperFlow, dFlow, hFlow, uFlow, lFlow, pFlow, qFlow]
  exacts [hab, in_rng _ (.inl hu), hae, hbc, hcd, hde, hcf, heg, hfg,
    in_rng _ (.inl hl), hd, in_rng _ (.inl hh)]

/-- Explicit circular `(4 + 1 / (k + 1))`-flow on `G_{2k+1}` (`goldberg.tex:78`). -/
theorem hasCircularFlow_goldbergSnark {k : ℕ} (hk : 1 ≤ k) :
    (goldbergSnark k).HasCircularFlow (4 + 1 / ((k : ℝ) + 1)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Graph.hasCircularFlow_def]
  have hge1 : (1 : ℝ) ≤ 4 + 1 / ((k : ℝ) + 1) := by
    have h0 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    linarith
  refine ⟨hge1, ?_⟩
  refine Orientation.exists_isCircularFlow_of_abs_mem_Icc (o := goldbergOrient k)
    (f := fun e ↦ (goldbergUpperFlow e : ℝ) / ((k : ℝ) + 1))
    (?_) (fun e ↦ ?_)
  · have hflow := isFlow_goldbergUpperFlow k
    rw [Orientation.isFlow_def] at hflow ⊢
    intro v
    have hb : (goldbergOrient k).boundary (fun e ↦ (goldbergUpperFlow e : ℝ) / ((k : ℝ) + 1)) v =
        ((k : ℝ) + 1)⁻¹ *
          (goldbergOrient k).boundary (fun e ↦ (goldbergUpperFlow e : ℝ)) v := by
      let _ := Fintype.ofFinite E(goldbergSnark k); classical
      simp only [Orientation.boundary_eq_sum, div_eq_inv_mul, ← Finset.mul_sum, mul_sub]
    rw [hb, hflow v, mul_zero]
  · obtain ⟨hlo, hhi⟩ := abs_goldbergUpperFlow_mem_Icc hk e
    have hloR : (k : ℝ) + 1 ≤ |(goldbergUpperFlow e : ℝ)| := by exact_mod_cast hlo
    have hhiR : |(goldbergUpperFlow e : ℝ)| ≤ 3 * (k : ℝ) + 4 := by exact_mod_cast hhi
    rw [abs_div, abs_of_pos hkpos]
    refine ⟨(le_div_iff₀ hkpos).mpr (by linarith), (div_le_iff₀ hkpos).mpr ?_⟩
    have hmul : (4 + 1 / ((k : ℝ) + 1) - 1) * ((k : ℝ) + 1) = 3 * (k : ℝ) + 4 := by
      field_simp [hkpos.ne']
      ring
    linarith

/-- **Upper bound (`goldberg.tex:78`)**: `φ(G_{2k+1}) ≤ 4 + 1 / (k + 1)`. -/
theorem circularFlowNumber_goldbergSnark_le {k : ℕ} (hk : 1 ≤ k) :
    (goldbergSnark k).circularFlowNumber ≤ 4 + 1 / ((k : ℝ) + 1) :=
  Graph.circularFlowNumber_le_of_hasCircularFlow (hasCircularFlow_goldbergSnark hk)

theorem hasCircularFlow_reducedGoldbergGraph {k : ℕ} (hk : 1 ≤ k) :
    (reducedGoldbergGraph k).HasCircularFlow (4 + 1 / ((k : ℝ) + 1)) :=
  ((reducedGoldbergGraphIsoContractEdges k).hasCircularFlow_iff _).mp
    ((hasCircularFlow_goldbergSnark hk).contractEdges _)

theorem circularFlowNumber_reducedGoldbergGraph_le_goldbergSnark {k : ℕ}
    (hne : ∃ r, (goldbergSnark k).HasCircularFlow r) :
    (reducedGoldbergGraph k).circularFlowNumber ≤ (goldbergSnark k).circularFlowNumber := by
  rw [← (reducedGoldbergGraphIsoContractEdges k).circularFlowNumber_eq]
  exact Graph.circularFlowNumber_contractEdges_le (goldbergSnark k) hne (contractHubEdges k)

theorem bridgeless_reducedGoldbergGraph {k : ℕ} (hk : 1 ≤ k) :
    ∀ e ∈ E(reducedGoldbergGraph k), ¬ (reducedGoldbergGraph k).IsBridge e :=
  fun _ _ hbr ↦ hbr.not_hasCircularFlow _ (hasCircularFlow_reducedGoldbergGraph hk)

theorem bridgeless_goldbergSnark {k : ℕ} (hk : 1 ≤ k) :
    ∀ e ∈ E(goldbergSnark k), ¬ (goldbergSnark k).IsBridge e :=
  fun _ _ hbr ↦ hbr.not_hasCircularFlow _ (hasCircularFlow_goldbergSnark hk)

end UpperBoundFlow

/-! ### `V₄`-Flow Impossibility on `H_{2k+1}` (`Claim 1` Core) -/

section V4ParityObstruction

private theorem zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

private def nzBoolPair : Fin 3 → Bool × Bool
  | 0 => (true, false)
  | 1 => (false, true)
  | 2 => (true, true)

private def addBoolPair (x y : Bool × Bool) : Bool × Bool :=
  (xor x.1 y.1, xor x.2 y.2)

private def toBoolPair (x : Fin 2 → ZMod 2) : Bool × Bool :=
  (decide (x 0 = 1), decide (x 1 = 1))

private theorem exists_nzBoolPair (x : Fin 2 → ZMod 2) (hx : x ≠ 0) :
    ∃ a : Fin 3, nzBoolPair a = toBoolPair x := by
  rcases zmod2_cases (x 0) with h0 | h0 <;> rcases zmod2_cases (x 1) with h1 | h1
  · exfalso; apply hx; ext i; fin_cases i <;> simp [h0, h1]
  · exact ⟨1, by simp [nzBoolPair, toBoolPair, h0, h1]⟩
  · exact ⟨0, by simp [nzBoolPair, toBoolPair, h0, h1]⟩
  · exact ⟨2, by simp [nzBoolPair, toBoolPair, h0, h1]⟩

private theorem toBoolPair_add (x y : Fin 2 → ZMod 2) :
    toBoolPair (x + y) = addBoolPair (toBoolPair x) (toBoolPair y) := by
  rcases zmod2_cases (x 0) with hx0 | hx0 <;> rcases zmod2_cases (x 1) with hx1 | hx1 <;>
    rcases zmod2_cases (y 0) with hy0 | hy0 <;> rcases zmod2_cases (y 1) with hy1 | hy1 <;>
    simp [toBoolPair, addBoolPair, hx0, hx1, hy0, hy1]

private theorem toBoolPair_inj : Function.Injective toBoolPair := by
  intro x y h
  ext i
  rcases zmod2_cases (x 0) with hx0 | hx0 <;> rcases zmod2_cases (x 1) with hx1 | hx1 <;>
    rcases zmod2_cases (y 0) with hy0 | hy0 <;> rcases zmod2_cases (y 1) with hy1 | hy1 <;>
    simp [toBoolPair, hx0, hx1, hy0, hy1] at h <;>
    fin_cases i <;> simp [hx0, hx1, hy0, hy1]

private theorem toBoolPair_ne_zero {x : Fin 2 → ZMod 2} (hx : x ≠ 0) :
    toBoolPair x ≠ (false, false) := fun h ↦ by
  apply hx
  apply toBoolPair_inj
  simpa [toBoolPair] using h

private def checkBlockBool (u1 l1 u2 l2 ab cf : Fin 3) : Bool :=
  let a_u1 := nzBoolPair u1
  let a_l1 := nzBoolPair l1
  let a_u2 := nzBoolPair u2
  let a_l2 := nzBoolPair l2
  let a_ab := nzBoolPair ab
  let a_cf := nzBoolPair cf
  let a_ae := addBoolPair a_u1 a_ab
  let a_bc := addBoolPair a_ab a_u2
  let a_cd := addBoolPair a_bc a_cf
  let a_fg := addBoolPair a_l1 a_cf
  let a_eg := addBoolPair a_fg a_l2
  let a_de := addBoolPair a_ae a_eg
  let a_dh := addBoolPair a_cd a_de
  let zz := (false, false)
  if (a_ae != zz) && (a_bc != zz) && (a_cd != zz) && (a_fg != zz) &&
      (a_eg != zz) && (a_de != zz) && (a_dh != zz) then
    (u1 == l1) != (u2 == l2)
  else true

private theorem checkBlockBool_all :
    (List.finRange 3).all (fun u1 ↦
      (List.finRange 3).all (fun l1 ↦
        (List.finRange 3).all (fun u2 ↦
          (List.finRange 3).all (fun l2 ↦
            (List.finRange 3).all (fun ab ↦
              (List.finRange 3).all (fun cf ↦ checkBlockBool u1 l1 u2 l2 ab cf)))))) = true := by
  rfl

private theorem block_nz_parity_fin3 (u1 l1 u2 l2 ab cf : Fin 3) :
    let a_u1 := nzBoolPair u1
    let a_l1 := nzBoolPair l1
    let a_u2 := nzBoolPair u2
    let a_l2 := nzBoolPair l2
    let a_ab := nzBoolPair ab
    let a_cf := nzBoolPair cf
    let a_ae := addBoolPair a_u1 a_ab
    let a_bc := addBoolPair a_ab a_u2
    let a_cd := addBoolPair a_bc a_cf
    let a_fg := addBoolPair a_l1 a_cf
    let a_eg := addBoolPair a_fg a_l2
    let a_de := addBoolPair a_ae a_eg
    let a_dh := addBoolPair a_cd a_de
    a_ae ≠ (false, false) → a_bc ≠ (false, false) → a_cd ≠ (false, false) →
      a_fg ≠ (false, false) → a_eg ≠ (false, false) → a_de ≠ (false, false) →
      a_dh ≠ (false, false) → ((u1 = l1) ↔ (u2 ≠ l2)) := by
  have hcheck : checkBlockBool u1 l1 u2 l2 ab cf = true := by
    have h := checkBlockBool_all
    simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
    exact h u1 l1 u2 l2 ab cf
  intro a_u1 a_l1 a_u2 a_l2 a_ab a_cf a_ae a_bc a_cd a_fg a_eg a_de a_dh
    h1 h2 h3 h4 h5 h6 h7
  dsimp only [checkBlockBool] at hcheck
  have hcond : ((a_ae != (false, false)) && (a_bc != (false, false)) &&
      (a_cd != (false, false)) && (a_fg != (false, false)) && (a_eg != (false, false)) &&
      (a_de != (false, false)) && (a_dh != (false, false))) = true := by
    simp [a_ae, a_bc, a_cd, a_fg, a_eg, a_de, a_dh, h1, h2, h3, h4, h5, h6, h7]
  rw [hcond] at hcheck
  have hif : (if true = true then (u1 == l1) != (u2 == l2) else true) =
      ((u1 == l1) != (u2 == l2)) := by simp
  rw [hif] at hcheck
  cases h11 : (u1 == l1) <;> cases h22 : (u2 == l2)
  · simp [h11, h22] at hcheck
  · simp only [beq_eq_false_iff_ne] at h11; simp only [beq_iff_eq] at h22
    exact ⟨fun h ↦ absurd h h11, fun h ↦ absurd h22 h⟩
  · simp only [beq_iff_eq] at h11; simp only [beq_eq_false_iff_ne] at h22
    exact ⟨fun _ ↦ h22, fun _ ↦ h11⟩
  · simp [h11, h22] at hcheck

private theorem reducedOrient_boundary_eq {k : ℕ} {A : Type*} [AddCommGroup A]
    (F : E(reducedGoldbergGraph k) → A) (s : BlockSlot) (i : ZMod (2 * k + 1)) :
    (reducedOrient k).boundary F ⟨.block s i, by simp⟩ =
      let Gv (slot : ReducedEdgeSlot) (j : ZMod (2 * k + 1)) : A := F ⟨(slot, j), by simp⟩
      match s with
      | .a => Gv .ba (i - 1) - (Gv .ab i + Gv .ae i)
      | .b => Gv .ab i - (Gv .ba i + Gv .bc i)
      | .c => Gv .bc i - (Gv .cd i + Gv .cf i)
      | .d => Gv .cd i - (Gv .de i + Gv .dh i)
      | .e => Gv .ae i + Gv .de i - Gv .eg i
      | .f => Gv .cf i + Gv .gf (i - 1) - Gv .fg i
      | .g => Gv .eg i + Gv .fg i - Gv .gf i := by
  classical
  have hsum (q : E(reducedGoldbergGraph k) → V(reducedGoldbergGraph k)) :
      (∑ e : E(reducedGoldbergGraph k) with q e = ⟨.block s i, by simp⟩, F e) =
        ∑ slot : ReducedEdgeSlot, ∑ j : ZMod (2 * k + 1),
          if (q ⟨(slot, j), by simp⟩).1 = .block s i then F ⟨(slot, j), by simp⟩ else 0 := by
    rw [Finset.sum_filter]
    let eEquiv : E(reducedGoldbergGraph k) ≃ ReducedEdge k :=
      { toFun := fun e ↦ e.1
        invFun := fun e ↦ ⟨e, by simp⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have heq : (∑ e : E(reducedGoldbergGraph k),
          if q e = ⟨.block s i, by simp⟩ then F e else 0) =
        ∑ e : ReducedEdge k,
          if (q ⟨e, by simp⟩).1 = .block s i then F ⟨e, by simp⟩ else 0 := by
      refine Fintype.sum_equiv eEquiv
        (fun e ↦ if q e = ⟨.block s i, by simp⟩ then F e else 0)
        (fun e ↦ if (q ⟨e, by simp⟩).1 = .block s i then F ⟨e, by simp⟩ else 0) fun e ↦ ?_
      simp [eEquiv, Subtype.ext_iff]
    rw [heq, Fintype.sum_prod_type]
  rw [(reducedOrient k).boundary_eq_sum, hsum, hsum]
  simp only [reducedOrient_head, reducedOrient_tail]
  have huniv : (Finset.univ : Finset ReducedEdgeSlot) =
      {.ab, .ba, .ae, .bc, .cd, .de, .cf, .eg, .fg, .gf, .dh} := by decide
  have hsum_slot : ∀ f : ReducedEdgeSlot → A,
      (∑ slot : ReducedEdgeSlot, f slot) =
        f .ab + f .ba + f .ae + f .bc + f .cd + f .de +
          f .cf + f .eg + f .fg + f .gf + f .dh := fun f ↦ by
    rw [huniv]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    abel
  have hite_id (g : ZMod (2 * k + 1) → A) (j0 : ZMod (2 * k + 1)) :
      (∑ j : ZMod (2 * k + 1), if j = j0 then g j else 0) = g j0 := by
    simp [Finset.sum_ite_eq']
  have hite_succ (g : ZMod (2 * k + 1) → A) (j0 : ZMod (2 * k + 1)) :
      (∑ j : ZMod (2 * k + 1), if j + 1 = j0 then g j else 0) = g (j0 - 1) := by
    have hiff (j : ZMod (2 * k + 1)) : (j + 1 = j0) ↔ (j = j0 - 1) :=
      ⟨fun h ↦ eq_sub_of_add_eq h, fun h ↦ by rw [h, sub_add_cancel]⟩
    simp_rw [hiff]
    simp [Finset.sum_ite_eq']
  cases s <;>
    simp [hsum_slot, hite_id, hite_succ]

/-- Parity obstruction for **Claim 1** (`goldberg.tex:172-186`): `H_{2k+1}` admits no
nowhere-zero `(Fin 2 → ZMod 2)`-flow. -/
theorem not_isNowhereZeroFlow_fin2_zmod2_reducedGoldbergGraph (k : ℕ) :
    ¬ ∃ (o : (reducedGoldbergGraph k).Orientation)
      (f : E(reducedGoldbergGraph k) → Fin 2 → ZMod 2), o.IsNowhereZeroFlow f := by
  rintro ⟨o, f0, hf0⟩
  have hpos : 0 < (reducedGoldbergGraph k).flowCount (Fin 2 → ZMod 2) :=
    (o.exists_isNowhereZeroFlow_iff_flowCount_pos _).mp ⟨f0, hf0⟩
  obtain ⟨f, hf⟩ :=
    ((reducedOrient k).exists_isNowhereZeroFlow_iff_flowCount_pos (Fin 2 → ZMod 2)).mpr hpos
  obtain ⟨hf_flow, hf_nz⟩ := ((reducedOrient k).isNowhereZeroFlow_def f).mp hf
  let Gv (s : ReducedEdgeSlot) (i : ZMod (2 * k + 1)) : Fin 2 → ZMod 2 := f ⟨(s, i), by simp⟩
  have z2_sub_eq_add (x y : Fin 2 → ZMod 2) : x - y = x + y := by
    ext t
    rcases zmod2_cases (x t) with h | h <;> rcases zmod2_cases (y t) with h' | h' <;>
      rw [Pi.sub_apply, Pi.add_apply, h, h'] <;> decide
  have z2_self (x : Fin 2 → ZMod 2) : x + x = 0 := by
    ext t
    rcases zmod2_cases (x t) with h | h <;> rw [Pi.add_apply, Pi.zero_apply, h] <;> decide
  have z2_solve2 {x y z : Fin 2 → ZMod 2} (h : x + (y + z) = 0) : z = x + y := by
    calc z = z + (x + x) + (y + y) := by rw [z2_self x, z2_self y, add_zero, add_zero]
      _ = (x + (y + z)) + (x + y) := by abel
      _ = x + y := by rw [h, zero_add]
  have z2_solve_mid {x y z : Fin 2 → ZMod 2} (h : x + (y + z) = 0) : y = x + z := by
    calc y = y + (x + x) + (z + z) := by rw [z2_self x, z2_self z, add_zero, add_zero]
      _ = (x + (y + z)) + (x + z) := by abel
      _ = x + z := by rw [h, zero_add]
  have z2_solve3_mid {x y z : Fin 2 → ZMod 2} (h : x + y + z = 0) : y = x + z := by
    rw [add_assoc] at h; exact z2_solve_mid h
  have z2_solve3_last {x y z : Fin 2 → ZMod 2} (h : x + y + z = 0) : z = x + y := by
    rw [add_assoc] at h; exact z2_solve2 h
  have z2_solve3_fst {x y z : Fin 2 → ZMod 2} (h : x + y + z = 0) : x = y + z := by
    calc x = x + (y + y) + (z + z) := by rw [z2_self y, z2_self z, add_zero, add_zero]
      _ = (x + y + z) + (y + z) := by abel
      _ = y + z := by rw [h, zero_add]
  have hstep (i : ZMod (2 * k + 1)) :
      (Gv .ba (i - 1) = Gv .gf (i - 1)) ↔ (Gv .ba i ≠ Gv .gf i) := by
    have heq (s : BlockSlot) : (reducedOrient k).boundary f ⟨.block s i, by simp⟩ = 0 :=
      (Orientation.isFlow_def (o := reducedOrient k) f).mp hf_flow ⟨.block s i, by simp⟩
    have ha := heq .a; have hb := heq .b; have hc := heq .c; have hd := heq .d
    have he := heq .e; have hf' := heq .f; have hg := heq .g
    rw [reducedOrient_boundary_eq] at ha hb hc hd he hf' hg
    simp only [z2_sub_eq_add] at ha hb hc hd he hf' hg
    have h_ae : Gv .ae i = Gv .ba (i - 1) + Gv .ab i := z2_solve2 ha
    have h_bc : Gv .bc i = Gv .ab i + Gv .ba i := z2_solve2 hb
    have h_cd : Gv .cd i = Gv .bc i + Gv .cf i := z2_solve_mid hc
    have h_fg : Gv .fg i = Gv .gf (i - 1) + Gv .cf i := by
      rw [add_comm (Gv .gf (i - 1)) (Gv .cf i)]
      exact z2_solve3_last hf'
    have h_eg : Gv .eg i = Gv .fg i + Gv .gf i := z2_solve3_fst hg
    have h_de : Gv .de i = Gv .ae i + Gv .eg i := z2_solve3_mid he
    have h_dh : Gv .dh i = Gv .cd i + Gv .de i := z2_solve2 hd
    dsimp only [Gv] at h_ae h_bc h_cd h_fg h_eg h_de h_dh
    obtain ⟨u1, hu1⟩ := exists_nzBoolPair _ (hf_nz ⟨(.ba, i - 1), by simp⟩)
    obtain ⟨l1, hl1⟩ := exists_nzBoolPair _ (hf_nz ⟨(.gf, i - 1), by simp⟩)
    obtain ⟨u2, hu2⟩ := exists_nzBoolPair _ (hf_nz ⟨(.ba, i), by simp⟩)
    obtain ⟨l2, hl2⟩ := exists_nzBoolPair _ (hf_nz ⟨(.gf, i), by simp⟩)
    obtain ⟨ab, hab⟩ := exists_nzBoolPair _ (hf_nz ⟨(.ab, i), by simp⟩)
    obtain ⟨cf, hcf⟩ := exists_nzBoolPair _ (hf_nz ⟨(.cf, i), by simp⟩)
    have hae_eq : addBoolPair (nzBoolPair u1) (nzBoolPair ab) =
        toBoolPair (f ⟨(.ae, i), by simp⟩) := by
      rw [hu1, hab, ← toBoolPair_add, ← h_ae]
    have hbc_eq : addBoolPair (nzBoolPair ab) (nzBoolPair u2) =
        toBoolPair (f ⟨(.bc, i), by simp⟩) := by
      rw [hab, hu2, ← toBoolPair_add, ← h_bc]
    have hcd_eq : addBoolPair (addBoolPair (nzBoolPair ab) (nzBoolPair u2)) (nzBoolPair cf) =
        toBoolPair (f ⟨(.cd, i), by simp⟩) := by
      rw [hbc_eq, hcf, ← toBoolPair_add, ← h_cd]
    have hfg_eq : addBoolPair (nzBoolPair l1) (nzBoolPair cf) =
        toBoolPair (f ⟨(.fg, i), by simp⟩) := by
      rw [hl1, hcf, ← toBoolPair_add, ← h_fg]
    have heg_eq : addBoolPair (addBoolPair (nzBoolPair l1) (nzBoolPair cf)) (nzBoolPair l2) =
        toBoolPair (f ⟨(.eg, i), by simp⟩) := by
      rw [hfg_eq, hl2, ← toBoolPair_add, ← h_eg]
    have hde_eq : addBoolPair (addBoolPair (nzBoolPair u1) (nzBoolPair ab))
        (addBoolPair (addBoolPair (nzBoolPair l1) (nzBoolPair cf)) (nzBoolPair l2)) =
        toBoolPair (f ⟨(.de, i), by simp⟩) := by
      rw [hae_eq, heg_eq, ← toBoolPair_add, ← h_de]
    have hdh_eq : addBoolPair
        (addBoolPair (addBoolPair (nzBoolPair ab) (nzBoolPair u2)) (nzBoolPair cf))
        (addBoolPair (addBoolPair (nzBoolPair u1) (nzBoolPair ab))
          (addBoolPair (addBoolPair (nzBoolPair l1) (nzBoolPair cf)) (nzBoolPair l2))) =
        toBoolPair (f ⟨(.dh, i), by simp⟩) := by
      rw [hcd_eq, hde_eq, ← toBoolPair_add, ← h_dh]
    have hpar := block_nz_parity_fin3 u1 l1 u2 l2 ab cf
      (hae_eq ▸ toBoolPair_ne_zero (hf_nz ⟨(.ae, i), by simp⟩))
      (hbc_eq ▸ toBoolPair_ne_zero (hf_nz ⟨(.bc, i), by simp⟩))
      (hcd_eq ▸ toBoolPair_ne_zero (hf_nz ⟨(.cd, i), by simp⟩))
      (hfg_eq ▸ toBoolPair_ne_zero (hf_nz ⟨(.fg, i), by simp⟩))
      (heg_eq ▸ toBoolPair_ne_zero (hf_nz ⟨(.eg, i), by simp⟩))
      (hde_eq ▸ toBoolPair_ne_zero (hf_nz ⟨(.de, i), by simp⟩))
      (hdh_eq ▸ toBoolPair_ne_zero (hf_nz ⟨(.dh, i), by simp⟩))
    have hinj : Function.Injective nzBoolPair := by decide +kernel
    have hL : (Gv .ba (i - 1) = Gv .gf (i - 1)) ↔ u1 = l1 := by
      dsimp only [Gv]
      rw [← toBoolPair_inj.eq_iff, ← hu1, ← hl1, hinj.eq_iff]
    have hR : (Gv .ba i ≠ Gv .gf i) ↔ u2 ≠ l2 := by
      dsimp only [Gv]
      rw [ne_eq, ← toBoolPair_inj.eq_iff, ← hu2, ← hl2, hinj.eq_iff]
    exact hL.trans (hpar.trans hR.symm)
  let P : ZMod (2 * k + 1) → Prop := fun i ↦ Gv .ba i = Gv .gf i
  have hP : ∀ n : ℕ, P (n : ZMod (2 * k + 1)) ↔ (P 0 ↔ Even n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := hstep (((n : ZMod (2 * k + 1)) + 1))
      rw [add_sub_cancel_right] at hs
      change P (n : ZMod (2 * k + 1)) ↔ ¬ P ((n : ZMod (2 * k + 1)) + 1) at hs
      have hcast : ((n + 1 : ℕ) : ZMod (2 * k + 1)) = (n : ZMod (2 * k + 1)) + 1 := by
        push_cast; rfl
      rw [hcast, Nat.even_add_one]
      tauto
  have hcyc := hP (2 * k + 1)
  rw [ZMod.natCast_self] at hcyc
  have hodd : ¬ Even (2 * k + 1) := by simp
  tauto

end V4ParityObstruction

/-! ### `Claim 1` (`4 < φ(H_{2k+1})`) and `Claim 8` (`∂(S) ≥ 4k + 9`) -/

section ClaimC4AndLargeBoundary

/-- **`Claim 1` (`goldberg.tex:172-174`)**: `4 < φ(H_{2k+1})`. -/
theorem four_lt_circularFlowNumber_reducedGoldbergGraph {k : ℕ} (hk : 1 ≤ k) :
    (4 : ℝ) < (reducedGoldbergGraph k).circularFlowNumber := by
  by_contra hle
  push Not at hle
  exact not_isNowhereZeroFlow_fin2_zmod2_reducedGoldbergGraph k
    (Graph.exists_isNowhereZeroFlow_fin2_zmod2_of_circularFlowNumber_le_four
      (bridgeless_reducedGoldbergGraph hk) hle)

/-- Every orientable balanced valuation `b` on `H_{2k+1}` satisfies `4 < φ(b)`. -/
theorem four_lt_valuationFlowNumber_of_reducedGoldbergGraph {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b) :
    (4 : ℝ) < (reducedGoldbergGraph k).valuationFlowNumber b := by
  have hle : (reducedGoldbergGraph k).circularFlowNumber ≤
      (reducedGoldbergGraph k).valuationFlowNumber b := by
    rw [Graph.circularFlowNumber_eq_sInf_valuationFlowNumber]
    exact csInf_le ⟨1, fun _ ⟨b', _, hEq⟩ ↦ hEq ▸ Graph.one_le_valuationFlowNumber _ b'⟩
      ⟨b, hb, rfl⟩
  exact (four_lt_circularFlowNumber_reducedGoldbergGraph hk).trans_le hle

/-- **`Claim 8` (`goldberg.tex:181-183`)**: if `b` is an orientable balanced
valuation on `H_{2k+1}` with `φ(b) < 4 + 1 / (k + 1)` and `S ⊑ H_{2k+1}` attains `φ(S, b) = φ(b)`,
then `∂(S) ≥ 4k + 9`. -/
theorem ncard_edgeCut_ge_four_mul_add_nine {k : ℕ} (hk : 1 ≤ k)
    {b : ReducedVertex k → ℤ} (hb : (reducedGoldbergGraph k).IsOrientableBalancedValuation b)
    (hval : (reducedGoldbergGraph k).valuationFlowNumber b < 4 + 1 / ((k : ℝ) + 1))
    {S : Set (ReducedVertex k)} (hS : ((reducedGoldbergGraph k).edgeCut S).Nonempty)
    (hS_eq : (reducedGoldbergGraph k).phiCut b S = (reducedGoldbergGraph k).valuationFlowNumber b) :
    4 * k + 9 ≤ ((reducedGoldbergGraph k).edgeCut S).ncard := by
  have h4 : 4 < (reducedGoldbergGraph k).phiCut b S :=
    hS_eq.symm ▸ four_lt_valuationFlowNumber_of_reducedGoldbergGraph hk hb
  have hup : (reducedGoldbergGraph k).phiCut b S < 4 + 1 / ((k + 1 : ℕ) : ℝ) := by
    rw [hS_eq, Nat.cast_add, Nat.cast_one]
    exact hval
  have h := ncard_edgeCut_ge_of_four_lt_phiCut hb hS (k := k + 1) (Nat.succ_pos k) h4 hup
  omega

end ClaimC4AndLargeBoundary

end Papers.arxiv_2109_02921
