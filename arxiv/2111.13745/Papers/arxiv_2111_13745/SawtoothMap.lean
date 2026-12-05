module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emerson León, Julián Pulido, "Combinatorial
   Relationship Between Finite Fields and Fixed Points of Functions Going Up and Down",
   arXiv:2111.13745, https://arxiv.org/abs/2111.13745. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.UnitInterval

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise-Linear Sawtooth Maps on the Unit Interval

This module formalizes, under standard Lean axioms, the piecewise-linear maps
$g_p, g_{p,I} : [0, 1] \to [0, 1]$ from `arXiv:2111.13745v3` (`ff2023.tex`, §1 and §6),
their branch evaluation formulas on the subintervals $[k / p, (k + 1) / p)$, and the continuity of
$g_p$ on $[0, 1]$.

## Main declarations

* `Papers.«arxiv-2111.13745».evenRange`: even natural numbers strictly less than `p`.
* `Papers.«arxiv-2111.13745».sawtoothGen`: generalized piecewise-linear map $g_{p,I}$ on
  `unitInterval`, with `sawtoothGen_apply_of_Ico`, `sawtoothGen_zero`, and `sawtoothGen_one`.
* `Papers.«arxiv-2111.13745».sawtooth`: continuous sawtooth map $g_p$ on `unitInterval`, with
  `sawtooth_apply_of_even`, `sawtooth_apply_of_odd`, and `continuous_sawtooth`.

## Source correspondence

* `ff2023.tex`, §1, Definition 1.1: `sawtooth`, `sawtooth_apply_of_even`,
  `sawtooth_apply_of_odd`, `continuous_sawtooth`.
* `ff2023.tex`, §6, Definition 6.1: `sawtoothGen`, `sawtoothGen_apply_of_Ico`,
  `sawtoothGen_zero`, `sawtoothGen_one`.
-/

public section

namespace Papers.arxiv_2111_13745

/-- The finite set of even natural numbers strictly less than `p`. -/
def evenRange (p : ℕ) : Finset ℕ :=
  (Finset.range p).filter Even

theorem evenRange_def (p : ℕ) : evenRange p = (Finset.range p).filter Even := by
  rfl

@[simp, grind =]
theorem mem_evenRange {p k : ℕ} : k ∈ evenRange p ↔ k < p ∧ Even k := by
  rw [evenRange_def, Finset.mem_filter, Finset.mem_range]

private lemma sawtoothGen_aux_mem {p : ℕ} (hp : 1 ≤ p) (I : Finset ℕ) (x : unitInterval) :
    let k := min ⌊(p : ℝ) * x.1⌋₊ (p - 1)
    (if k ∈ I then (p : ℝ) * x.1 - k else (k : ℝ) + 1 - (p : ℝ) * x.1) ∈ Set.Icc (0 : ℝ) 1 := by
  intro k
  have hx0 : 0 ≤ x.1 := x.2.1
  have hx1 : x.1 ≤ 1 := x.2.2
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) * x.1 := mul_nonneg hp_pos.le hx0
  have hbound : (k : ℝ) ≤ (p : ℝ) * x.1 ∧ (p : ℝ) * x.1 ≤ (k : ℝ) + 1 := by
    by_cases hx_lt : x.1 < 1
    · have hlt : (p : ℝ) * x.1 < p := by nlinarith
      have hfl_lt : ⌊(p : ℝ) * x.1⌋₊ < p := Nat.floor_lt hp_nonneg |>.mpr hlt
      have hk_eq : k = ⌊(p : ℝ) * x.1⌋₊ := min_eq_left (Nat.le_pred_of_lt hfl_lt)
      rw [hk_eq]
      exact ⟨Nat.floor_le hp_nonneg, (Nat.lt_floor_add_one _).le⟩
    · have hx_eq : x.1 = 1 := le_antisymm hx1 (not_lt.mp hx_lt)
      have hfl : ⌊(p : ℝ) * x.1⌋₊ = p := by rw [hx_eq, mul_one, Nat.floor_natCast]
      have hk_eq : k = p - 1 := by simp [k, hfl]
      rw [hk_eq, hx_eq, mul_one]
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp]; norm_num
      rw [hcast]
      constructor <;> linarith
  split_ifs <;> constructor <;> linarith

/-- The generalized piecewise-linear map $g_{p,I} : [0, 1] \to [0, 1]$ increasing with slope `p` on
`[k / p, (k + 1) / p)` when `k ∈ I` and decreasing with slope `-p` when `k ∉ I` (and extending the
last branch to `x = 1`). For `p = 0`, defaults to the zero map. -/
noncomputable def sawtoothGen (p : ℕ) (I : Finset ℕ) (x : unitInterval) : unitInterval :=
  if hp : 1 ≤ p then
    let k := min ⌊(p : ℝ) * x.1⌋₊ (p - 1)
    ⟨if k ∈ I then (p : ℝ) * x.1 - k else (k : ℝ) + 1 - (p : ℝ) * x.1,
      by exact sawtoothGen_aux_mem hp I x⟩
  else 0

theorem sawtoothGen_def (p : ℕ) (I : Finset ℕ) (x : unitInterval) :
    sawtoothGen p I x =
      if hp : 1 ≤ p then
        let k := min ⌊(p : ℝ) * x.1⌋₊ (p - 1)
        ⟨if k ∈ I then (p : ℝ) * x.1 - k else (k : ℝ) + 1 - (p : ℝ) * x.1,
          by exact sawtoothGen_aux_mem hp I x⟩
      else 0 := by
  rfl

/-- Evaluation formula for `sawtoothGen p I` on the half-open subinterval `[k / p, (k + 1) / p)`. -/
theorem sawtoothGen_apply_of_Ico {p : ℕ} (hp : 1 ≤ p) (I : Finset ℕ) {k : ℕ} (hk : k < p)
    {x : unitInterval} (hxL : (k : ℝ) / p ≤ x.1) (hxR : x.1 < (k + 1 : ℝ) / p) :
    (sawtoothGen p I x : ℝ) =
      if k ∈ I then (p : ℝ) * x.1 - k else (k : ℝ) + 1 - (p : ℝ) * x.1 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : (k : ℝ) ≤ (p : ℝ) * x.1 := (div_le_iff₀ hp_pos).mp hxL |>.trans_eq (by ring)
  have h2 : (p : ℝ) * x.1 < (k : ℝ) + 1 := by
    have := (lt_div_iff₀ hp_pos).mp hxR
    linarith
  have hfl : ⌊(p : ℝ) * x.1⌋₊ = k :=
    Nat.floor_eq_iff (mul_nonneg hp_pos.le x.2.1) |>.mpr ⟨h1, by exact_mod_cast h2⟩
  have hk_min : min ⌊(p : ℝ) * x.1⌋₊ (p - 1) = k := by
    rw [hfl]
    exact min_eq_left (Nat.le_pred_of_lt hk)
  rw [sawtoothGen_def, dite_eq_left hp]
  dsimp only
  rw [hk_min]

/-- Value of `sawtoothGen p I` at `0`. -/
@[simp]
theorem sawtoothGen_zero {p : ℕ} (hp : 1 ≤ p) (I : Finset ℕ) :
    (sawtoothGen p I 0 : ℝ) = if 0 ∈ I then 0 else 1 := by
  have h := sawtoothGen_apply_of_Ico hp I hp (x := (0 : unitInterval))
    (by simp) (by positivity)
  simpa using h

/-- Value of `sawtoothGen p I` at `1` (extending the `k = p - 1` branch continuously from the left).
-/
@[simp]
theorem sawtoothGen_one {p : ℕ} (hp : 1 ≤ p) (I : Finset ℕ) :
    (sawtoothGen p I 1 : ℝ) = if p - 1 ∈ I then 1 else 0 := by
  rw [sawtoothGen_def, dite_eq_left hp]
  dsimp only
  have hfl : ⌊(p : ℝ) * (1 : unitInterval).1⌋₊ = p := by
    change ⌊(p : ℝ) * 1⌋₊ = p
    rw [mul_one, Nat.floor_natCast]
  have hk_min : min ⌊(p : ℝ) * (1 : unitInterval).1⌋₊ (p - 1) = p - 1 := by
    rw [hfl]
    exact min_eq_right (Nat.sub_le p 1)
  rw [hk_min]
  change (if p - 1 ∈ I then (p : ℝ) * 1 - ((p - 1 : ℕ) : ℝ)
    else ((p - 1 : ℕ) : ℝ) + 1 - (p : ℝ) * 1) = if p - 1 ∈ I then 1 else 0
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp]; norm_num
  rw [hcast, mul_one]
  split_ifs <;> ring

/-- The continuous sawtooth map $g_p : [0, 1] \to [0, 1]$ going up and down `p` times, defined as
`sawtoothGen p (evenRange p)`. -/
noncomputable def sawtooth (p : ℕ) (x : unitInterval) : unitInterval :=
  sawtoothGen p (evenRange p) x

theorem sawtooth_def (p : ℕ) (x : unitInterval) :
    sawtooth p x = sawtoothGen p (evenRange p) x := by
  rfl

/-- On an even subinterval `[k / p, (k + 1) / p]`, `sawtooth p` equals `p * x - k`. -/
theorem sawtooth_apply_of_even {p : ℕ} (hp : 1 ≤ p) {k : ℕ} (hk : k < p) (heven : Even k)
    {x : unitInterval} (hxL : (k : ℝ) / p ≤ x.1) (hxR : x.1 ≤ (k + 1 : ℝ) / p) :
    (sawtooth p x : ℝ) = (p : ℝ) * x.1 - k := by
  rw [sawtooth_def]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  rcases lt_or_eq_of_le hxR with hlt | heq
  · rw [sawtoothGen_apply_of_Ico hp _ hk hxL hlt]
    simp [heven, hk]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hk1 | hk1
    · have hx1 : x = 1 := Subtype.ext (by
        rw [heq]
        have : ((k : ℝ) + 1) = p := by exact_mod_cast hk1
        rw [this, div_self hp_pos.ne']
        simp)
      subst hx1
      rw [sawtoothGen_one hp]
      have hkp : k = p - 1 := by omega
      subst hkp
      have hsub : p - 1 < p := Nat.sub_lt hp zero_lt_one
      simp only [mem_evenRange, hsub, heven, and_self, ↓reduceIte]
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp]; norm_num
      change (1 : ℝ) = (p : ℝ) * 1 - ((p - 1 : ℕ) : ℝ)
      rw [hcast]
      ring
    · have hxL' : (↑(k + 1) : ℝ) / p ≤ x.1 := by rw [heq]; push_cast; rfl
      have hxR' : x.1 < (↑(k + 1) + 1 : ℝ) / p := by
        rw [heq, div_lt_div_iff_of_pos_right hp_pos]
        push_cast
        linarith
      have h := sawtoothGen_apply_of_Ico hp (evenRange p) hk1 hxL' hxR'
      rw [h]
      have hodd : ¬ Even (k + 1) := by rwa [Nat.even_add_one, not_not]
      simp only [mem_evenRange, hk1, hodd, and_false, ↓reduceIte]
      rw [heq]
      push_cast
      field_simp
      ring

/-- On an odd subinterval `[k / p, (k + 1) / p]`, `sawtooth p` equals `k + 1 - p * x`. -/
theorem sawtooth_apply_of_odd {p : ℕ} (hp : 1 ≤ p) {k : ℕ} (hk : k < p) (hodd : Odd k)
    {x : unitInterval} (hxL : (k : ℝ) / p ≤ x.1) (hxR : x.1 ≤ (k + 1 : ℝ) / p) :
    (sawtooth p x : ℝ) = (k : ℝ) + 1 - (p : ℝ) * x.1 := by
  rw [sawtooth_def]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hnot : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
  rcases lt_or_eq_of_le hxR with hlt | heq
  · rw [sawtoothGen_apply_of_Ico hp _ hk hxL hlt]
    simp [hnot]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hk1 | hk1
    · have hx1 : x = 1 := Subtype.ext (by
        rw [heq]
        have : ((k : ℝ) + 1) = p := by exact_mod_cast hk1
        rw [this, div_self hp_pos.ne']
        simp)
      subst hx1
      rw [sawtoothGen_one hp]
      have hkp : k = p - 1 := by omega
      subst hkp
      have hsub : p - 1 < p := Nat.sub_lt hp zero_lt_one
      simp only [mem_evenRange, hsub, hnot, and_false, ↓reduceIte]
      have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp]; norm_num
      change (0 : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 - (p : ℝ) * 1
      rw [hcast]
      ring
    · have hxL' : (↑(k + 1) : ℝ) / p ≤ x.1 := by rw [heq]; push_cast; rfl
      have hxR' : x.1 < (↑(k + 1) + 1 : ℝ) / p := by
        rw [heq, div_lt_div_iff_of_pos_right hp_pos]
        push_cast
        linarith
      have h := sawtoothGen_apply_of_Ico hp (evenRange p) hk1 hxL' hxR'
      rw [h]
      have heven1 : Even (k + 1) := Nat.even_add_one.mpr hnot
      simp only [mem_evenRange, hk1, heven1, and_self, ↓reduceIte]
      rw [heq]
      push_cast
      field_simp

@[simp]
theorem sawtooth_zero {p : ℕ} (hp : 1 ≤ p) : sawtooth p 0 = 0 := by
  ext
  rw [sawtooth_def, sawtoothGen_zero hp]
  have h0 : 0 ∈ evenRange p := mem_evenRange.mpr ⟨hp, Even.zero⟩
  simp [h0]

theorem sawtooth_one {p : ℕ} (hp : 1 ≤ p) :
    (sawtooth p 1 : ℝ) = if Even (p - 1) then 1 else 0 := by
  rw [sawtooth_def, sawtoothGen_one hp]
  simp [Nat.sub_lt hp zero_lt_one]

/-- The piecewise-linear sawtooth map `sawtooth p : [0, 1] → [0, 1]` is continuous. -/
@[continuity, fun_prop]
theorem continuous_sawtooth (p : ℕ) : Continuous (sawtooth p) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hconst : sawtooth 0 = fun _ ↦ (0 : unitInterval) := by
      ext x
      simp [sawtooth_def, sawtoothGen_def]
    rw [hconst]
    exact continuous_const
  · rw [continuous_iff_isClosed]
    intro C hC
    obtain ⟨D, hD_closed, rfl⟩ := isClosed_induced_iff.mp hC
    let S : Fin p → Set unitInterval :=
      fun k ↦ {x | (k.1 : ℝ) / p ≤ x.1 ∧ x.1 ≤ (k.1 + 1 : ℝ) / p}
    let f : Fin p → ℝ → ℝ :=
      fun k t ↦ if Even k.1 then (p : ℝ) * t - k.1 else (k.1 : ℝ) + 1 - (p : ℝ) * t
    have hpre : (sawtooth p) ⁻¹' (Subtype.val ⁻¹' D) =
        ⋃ k : Fin p, S k ∩ (fun x : unitInterval ↦ f k x.1) ⁻¹' D := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hx
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
        by_cases hx1 : x.1 = 1
        · refine ⟨⟨p - 1, Nat.sub_lt hp zero_lt_one⟩, ⟨?_, ?_⟩, ?_⟩
          · have hle : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
            rw [hx1]
            exact div_le_one_of_le₀ hle hp_pos.le
          · have hcast : ((p - 1 : ℕ) : ℝ) + 1 = p := by
              rw [Nat.cast_sub hp]
              push_cast
              ring
            rw [hx1, hcast, div_self hp_pos.ne']
          · have hval : (sawtooth p x : ℝ) = f ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ x.1 := by
              have hx_eq : x = 1 := Subtype.ext (by simp [hx1])
              rw [hx_eq, sawtooth_one hp]
              dsimp [f]
              have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp]; norm_num
              rw [hcast]
              change (if Even (p - 1) then (1 : ℝ) else 0) =
                if Even (p - 1) then (p : ℝ) * 1 - ((p : ℝ) - 1)
                else ((p : ℝ) - 1) + 1 - (p : ℝ) * 1
              split_ifs <;> ring
            rwa [← hval]
        · have hx_lt : x.1 < 1 := lt_of_le_of_ne x.2.2 hx1
          have hfl_lt : ⌊(p : ℝ) * x.1⌋₊ < p :=
            (Nat.floor_lt (mul_nonneg hp_pos.le x.2.1)).mpr (by nlinarith)
          let k : Fin p := ⟨⌊(p : ℝ) * x.1⌋₊, hfl_lt⟩
          have hkL : (k.1 : ℝ) / p ≤ x.1 := by
            rw [div_le_iff₀ hp_pos, mul_comm]
            exact Nat.floor_le (mul_nonneg hp_pos.le x.2.1)
          have hkR : x.1 ≤ (k.1 + 1 : ℝ) / p := by
            rw [le_div_iff₀ hp_pos, mul_comm]
            exact (Nat.lt_floor_add_one ((p : ℝ) * x.1)).le
          refine ⟨k, ⟨hkL, hkR⟩, ?_⟩
          have hval : (sawtooth p x : ℝ) = f k x.1 := by
            dsimp [f]
            split_ifs with hev
            · exact sawtooth_apply_of_even hp k.2 hev hkL hkR
            · exact sawtooth_apply_of_odd hp k.2 (Nat.not_even_iff_odd.mp hev) hkL hkR
          rwa [← hval]
      · rintro ⟨k, ⟨hkL, hkR⟩, hxD⟩
        have hval : (sawtooth p x : ℝ) = f k x.1 := by
          dsimp [f]
          split_ifs with hev
          · exact sawtooth_apply_of_even hp k.2 hev hkL hkR
          · exact sawtooth_apply_of_odd hp k.2 (Nat.not_even_iff_odd.mp hev) hkL hkR
        rwa [hval]
    rw [hpre]
    refine isClosed_iUnion_of_finite fun k ↦ IsClosed.inter ?_ ?_
    · exact isClosed_Icc.preimage continuous_subtype_val
    · refine hD_closed.preimage ?_
      dsimp [f]
      split_ifs <;> fun_prop

end Papers.arxiv_2111_13745
