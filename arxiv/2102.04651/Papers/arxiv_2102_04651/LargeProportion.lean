module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Rödl, Marcelo Sales, "A blurred
   view of Van der Waerden type theorems", arXiv:2102.04651, https://arxiv.org/abs/2102.04651,
   DOI: https://doi.org/10.1017/s0963548321000535. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04651.LowerBoundDefs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Resonant Step Selection, Block Concentration, and the Inductive Coloring Step

This module proves the core propositions and inductive step of the Van der Waerden lower-bound
construction in Section 2.2 of Rödl and Sales, *A blurred view of Van der Waerden type theorems*
(`arXiv:2102.04651`, `arXiv:2102.04651v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.04651».exists_index_far_from_multiples`: existence of a block scale
  $1 \le j_0 \le s / 2$ for which every integer multiple $m D_{j_0} / (r - 1)!$ has distance at
  least $N_0 / (2 s (r - 1)!)$ from a non-small common difference $d$.
* `Papers.«arxiv-2102.04651».exists_intervalYij_inter_card_ge`: every monochromatic
  $\mathrm{AP}_k(\varepsilon)$ in $[N_1]$ under `inductiveColoring` meets at least one level-2
  interval $Y_{i_1, j_1}$ in at least $k / s$ points.
* `Papers.«arxiv-2102.04651».not_hasMonoApproxArithProg_inductiveColoring`: inductive step showing
  that if $\varphi_0$ avoids monochromatic $\mathrm{AP}_{k_0}(\varepsilon)$ on $[N_0]$, then
  `inductiveColoring` avoids monochromatic $\mathrm{AP}_k(\varepsilon)$ on $[N_1]$.

## Source correspondence

Corresponds to `FuzzyAP_k.tex` (`arXiv:2102.04651v2`), Section 2.2
(lines 515–640):
* `\label{prop:dunhappy}`: `Papers.«arxiv-2102.04651».exists_index_far_from_multiples`.
* `\label{eq:6}`, `\label{eq:middle}`, `\label{eq:7}`, `\label{eq:special}`, `\label{eq:*}`, and
  `\label{prop:largeprop}`: `Papers.«arxiv-2102.04651».exists_intervalYij_inter_card_ge`.
* Inductive step of `\label{th:lowerboundwaerden}` (lines 633–638):
  `Papers.«arxiv-2102.04651».not_hasMonoApproxArithProg_inductiveColoring`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_04651

section NonResonantIndex

private theorem dist_nearest_int_ge_half {y : ℝ} {q : ℤ} (hq : q ≠ ⌊y + 1 / 2⌋) :
    (1 / 2 : ℝ) ≤ |y - (q : ℝ)| := by
  set p : ℤ := ⌊y + 1 / 2⌋
  have hp_le : (p : ℝ) ≤ y + 1 / 2 := Int.floor_le (y + 1 / 2)
  have hp_lt : y + 1 / 2 < (p : ℝ) + 1 := Int.lt_floor_add_one (y + 1 / 2)
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · have hqp : (q : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (show q + 1 ≤ p by omega)
    have hdiff : 1 / 2 ≤ y - (q : ℝ) := by linarith
    exact le_trans hdiff (le_abs_self _)
  · have hpq : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show p + 1 ≤ q by omega)
    have hdiff : 1 / 2 ≤ (q : ℝ) - y := by linarith
    have habs : (q : ℝ) - y ≤ |y - (q : ℝ)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact le_trans hdiff habs

/-- Non-resonance index: if `d > N₀ / (s * (r - 1)!)` and
`d ≤ exp(0.9 * s) * N₀ / (2 * s * (r - 1)!)` with `s = 2 * s_half` and `lcmThreshold ≤ s_half`,
there exists `j₀ ∈ Finset.Icc 1 s_half` such that every integer multiple `m * D_{j₀} / (r - 1)!`
has distance at least `N₀ / (2 * s * (r - 1)!)` from `d`. -/
theorem exists_index_far_from_multiples {M₀ r s_half : ℕ} (hM₀ : 1 ≤ M₀) (hr : 2 ≤ r)
    (hs_lcm : lcmThreshold ≤ s_half) {d : ℝ}
    (hd_gt : (baseSize M₀ r s_half : ℝ) /
      (((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) < d)
    (hd_le : d ≤ Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) *
      (baseSize M₀ r s_half : ℝ) /
      (2 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ))) :
    ∃ j₀ ∈ Finset.Icc 1 s_half, ∀ m : ℤ,
      (baseSize M₀ r s_half : ℝ) /
        (2 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) ≤
        |d - (m : ℝ) * (blockLen M₀ r s_half j₀ : ℝ) / (Nat.factorial (r - 1) : ℝ)| := by
  have hs4 : 4 ≤ s_half := le_trans lcmThreshold_ge_four hs_lcm
  have hs_pos : (0 : ℝ) < ((2 * s_half : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * s_half by omega)
  have hr_fact_ge : 1 ≤ Nat.factorial (r - 1) :=
    le_trans (show 1 ≤ r - 1 by omega) (Nat.self_le_factorial (r - 1))
  have hfact_pos : (0 : ℝ) < (Nat.factorial (r - 1) : ℝ) := by exact_mod_cast hr_fact_ge
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hbase_R : (baseSize M₀ r s_half : ℝ) =
      ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ) * (M₀ : ℝ) := by
    rw [baseSize_def]; push_cast; ring
  have hbase_div : (baseSize M₀ r s_half : ℝ) /
      (((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) = (M₀ : ℝ) := by
    rw [hbase_R]; field_simp
  have hbase_half_div : (baseSize M₀ r s_half : ℝ) /
      (2 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) = (M₀ : ℝ) / 2 := by
    rw [hbase_R]; field_simp
  set S : Finset ℕ := Finset.Icc (s_half + 1) (2 * s_half)
  set L : ℕ := S.lcm id
  have hexp_L : Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) ≤ (L : ℝ) :=
    exp_le_lcm_of_lcmThreshold_le hs_lcm
  have hL_pos_R : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hexp_L
  have hL_pos : 0 < L := by exact_mod_cast hL_pos_R
  have hs1_mem : s_half + 1 ∈ S := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hs1_dvd : s_half + 1 ∣ L := Finset.dvd_lcm hs1_mem
  have hL_ge5 : 5 ≤ L := le_trans (by omega : 5 ≤ s_half + 1) (Nat.le_of_dvd hL_pos hs1_dvd)
  have hd_gt_M₀ : (M₀ : ℝ) < d := by linarith
  have hd_le_L : d ≤ (L : ℝ) * (M₀ : ℝ) / 2 := by
    have h1 : Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) * (baseSize M₀ r s_half : ℝ) /
        (2 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) =
        Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) * (M₀ : ℝ) / 2 := by
      rw [hbase_R]; field_simp
    have h2 : Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) * (M₀ : ℝ) ≤
        (L : ℝ) * (M₀ : ℝ) := mul_le_mul_of_nonneg_right hexp_L hM₀_pos.le
    linarith
  set y : ℝ := d / (M₀ : ℝ)
  have hy_gt1 : 1 < y := (one_lt_div hM₀_pos).mpr hd_gt_M₀
  have hy_le : y ≤ (L : ℝ) / 2 := by
    rw [div_le_iff₀ hM₀_pos]
    linarith
  set p : ℤ := ⌊y + 1 / 2⌋
  have hp_gt : (1 / 2 : ℝ) < (p : ℝ) := by
    have hlt := Int.lt_floor_add_one (y + 1 / 2)
    linarith
  have hp_pos : 1 ≤ p := by
    have h0 : (0 : ℤ) < p := by exact_mod_cast (by linarith : (0 : ℝ) < (p : ℝ))
    omega
  have hp_lt_L : p < (L : ℤ) := by
    have hfl : (p : ℝ) ≤ y + 1 / 2 := Int.floor_le (y + 1 / 2)
    have hL5R : (5 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge5
    have hltR : ((p : ℤ) : ℝ) < ((L : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast hltR
  set pNat : ℕ := p.toNat
  have hpNat_cast : (pNat : ℤ) = p := Int.toNat_of_nonneg (by omega)
  have hpNat_pos : 0 < pNat := by omega
  have hpNat_lt_L : pNat < L := by omega
  have hex_u : ∃ u ∈ S, ¬ u ∣ pNat := by
    by_contra hall
    push Not at hall
    have hL_dvd : L ∣ pNat := Finset.lcm_dvd hall
    have hL_le : L ≤ pNat := Nat.le_of_dvd hpNat_pos hL_dvd
    omega
  obtain ⟨u, hu_mem, hu_ndvd⟩ := hex_u
  obtain ⟨hu_lo, hu_hi⟩ := Finset.mem_Icc.mp hu_mem
  let j₀ : ℕ := 2 * s_half + 1 - u
  have hj₀_mem : j₀ ∈ Finset.Icc 1 s_half := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hj₀_sub : 2 * s_half - j₀ + 1 = u := by omega
  refine ⟨j₀, hj₀_mem, fun m ↦ ?_⟩
  rw [hbase_half_div]
  have hblk_div : (blockLen M₀ r s_half j₀ : ℝ) / (Nat.factorial (r - 1) : ℝ) =
      (u : ℝ) * (M₀ : ℝ) := by
    rw [blockLen_def, hj₀_sub]
    push_cast
    field_simp
  have hterm : (m : ℝ) * (blockLen M₀ r s_half j₀ : ℝ) / (Nat.factorial (r - 1) : ℝ) =
      ((m * (u : ℤ) : ℤ) : ℝ) * (M₀ : ℝ) := by
    rw [mul_div_assoc, hblk_div]
    push_cast
    ring
  rw [hterm]
  have hmu_ne : m * (u : ℤ) ≠ p := by
    intro heq
    have hm_pos : 1 ≤ m := by
      by_contra hm_le
      have hu_nonneg : (0 : ℤ) ≤ (u : ℤ) := by positivity
      have hprod_nonpos : m * (u : ℤ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by omega) hu_nonneg
      omega
    have hm_cast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
    have hEqNat : u * m.toNat = pNat := by
      have hZ : ((u * m.toNat : ℕ) : ℤ) = (pNat : ℤ) := by
        push_cast
        rw [hm_cast, hpNat_cast, mul_comm, heq]
      exact_mod_cast hZ
    exact hu_ndvd ⟨m.toNat, hEqNat.symm⟩
  have hdist_y : (1 / 2 : ℝ) ≤ |y - ((m * (u : ℤ) : ℤ) : ℝ)| :=
    dist_nearest_int_ge_half hmu_ne
  have hmul := mul_le_mul_of_nonneg_right hdist_y hM₀_pos.le
  have hid1 : (1 / 2 : ℝ) * (M₀ : ℝ) = (M₀ : ℝ) / 2 := by ring
  have hid2 : |y - ((m * (u : ℤ) : ℤ) : ℝ)| * (M₀ : ℝ) =
      |d - ((m * (u : ℤ) : ℤ) : ℝ) * (M₀ : ℝ)| := by
    calc
      |y - ((m * (u : ℤ) : ℤ) : ℝ)| * (M₀ : ℝ)
        = |y - ((m * (u : ℤ) : ℤ) : ℝ)| * |(M₀ : ℝ)| := by rw [abs_of_pos hM₀_pos]
      _ = |(y - ((m * (u : ℤ) : ℤ) : ℝ)) * (M₀ : ℝ)| := (abs_mul _ _).symm
      _ = |d - ((m * (u : ℤ) : ℤ) : ℝ) * (M₀ : ℝ)| := by
          congr 1; dsimp only [y]; field_simp
  rwa [hid1, hid2] at hmul

end NonResonantIndex

section LinearizedIntervals

private def iOf (s_half p : ℕ) : ℕ :=
  p / s_half + 1

private def jOf (s_half p : ℕ) : ℕ :=
  p % s_half + 1

private def betaLin (M₀ r s_half t p : ℕ) : ℕ :=
  betaOffset M₀ r s_half t (iOf s_half p) (jOf s_half p)

private def yLin (M₀ r s_half t p : ℕ) : Finset ℕ :=
  intervalYij M₀ r s_half t (iOf s_half p) (jOf s_half p)

private theorem iOf_mem_Icc {w s_half p : ℕ} (hs : 1 ≤ s_half) (hp : p < w * s_half) :
    iOf s_half p ∈ Finset.Icc 1 w := by
  rw [Finset.mem_Icc]
  have hdiv : p / s_half < w := (Nat.div_lt_iff_lt_mul hs).mpr hp
  dsimp only [iOf]
  exact ⟨Nat.le_add_left 1 _, by omega⟩

private theorem jOf_mem_Icc {s_half : ℕ} (hs : 1 ≤ s_half) (p : ℕ) :
    jOf s_half p ∈ Finset.Icc 1 s_half := by
  rw [Finset.mem_Icc]
  have hmod : p % s_half < s_half := Nat.mod_lt p hs
  dsimp only [jOf]
  exact ⟨Nat.le_add_left 1 _, by omega⟩

private theorem betaLin_succ (M₀ r s_half t : ℕ) (hs : 1 ≤ s_half) (p : ℕ) :
    betaLin M₀ r s_half t (p + 1) =
      betaLin M₀ r s_half t p + r * t * blockLen M₀ r s_half (jOf s_half p) := by
  have hmod : p % s_half < s_half := Nat.mod_lt p hs
  have hdecomp : s_half * (p / s_half) + p % s_half = p := Nat.div_add_mod p s_half
  by_cases hwrap : p % s_half + 1 < s_half
  · have hp1_eq : p + 1 = (p % s_half + 1) + s_half * (p / s_half) := by omega
    have hdiv1 : (p + 1) / s_half = p / s_half := by
      rw [hp1_eq, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hwrap, zero_add]
    have hmod1 : (p + 1) % s_half = p % s_half + 1 := by
      rw [hp1_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwrap]
    have hi_eq : iOf s_half (p + 1) = iOf s_half p := by dsimp only [iOf]; rw [hdiv1]
    have hj_eq : jOf s_half (p + 1) = jOf s_half p + 1 := by dsimp only [jOf]; rw [hmod1]
    dsimp only [betaLin]
    rw [hi_eq, hj_eq]
    exact betaOffset_step M₀ r s_half t (iOf s_half p) (jOf s_half p)
      (Finset.mem_Icc.mp (jOf_mem_Icc hs p)).1
  · have hrem_eq : p % s_half + 1 = s_half := by omega
    have hp1_eq : p + 1 = s_half * (p / s_half + 1) := by
      calc
        p + 1 = s_half * (p / s_half) + (p % s_half + 1) := by omega
        _ = s_half * (p / s_half) + s_half := by rw [hrem_eq]
        _ = s_half * (p / s_half + 1) := by ring
    have hdiv1 : (p + 1) / s_half = p / s_half + 1 := by
      rw [hp1_eq, Nat.mul_div_right _ hs]
    have hmod1 : (p + 1) % s_half = 0 := by
      rw [hp1_eq, Nat.mul_mod_right]
    have hi_eq : iOf s_half (p + 1) = iOf s_half p + 1 := by dsimp only [iOf]; rw [hdiv1]
    have hj1_eq : jOf s_half (p + 1) = 1 := by dsimp only [jOf]; rw [hmod1]
    have hj_eq : jOf s_half p = s_half := by dsimp only [jOf]; omega
    dsimp only [betaLin]
    rw [hi_eq, hj1_eq, hj_eq]
    exact betaOffset_wrap M₀ r s_half t (iOf s_half p) (Nat.le_add_left 1 _) hs

private theorem betaLin_mono (M₀ r s_half t : ℕ) (hs : 1 ≤ s_half) :
    Monotone (betaLin M₀ r s_half t) :=
  monotone_nat_of_le_succ fun p ↦ by rw [betaLin_succ M₀ r s_half t hs p]; omega

private theorem yLin_eq_Icc (M₀ r s_half t : ℕ) (hs : 1 ≤ s_half) (p : ℕ) :
    yLin M₀ r s_half t p =
      Finset.Icc (betaLin M₀ r s_half t p + 1) (betaLin M₀ r s_half t (p + 1)) := by
  rw [betaLin_succ M₀ r s_half t hs p]
  dsimp only [yLin, betaLin]
  exact intervalYij_def _ _ _ _ _ _

private theorem card_yLin (M₀ r s_half t p : ℕ) :
    (yLin M₀ r s_half t p).card = r * t * blockLen M₀ r s_half (jOf s_half p) :=
  card_intervalYij M₀ r s_half t (iOf s_half p) (jOf s_half p)

private theorem le_betaLin_of_mem_yLin_lt {M₀ r s_half t q p z : ℕ} (hs : 1 ≤ s_half)
    (hqp : q < p) (hz : z ∈ yLin M₀ r s_half t q) :
    z ≤ betaLin M₀ r s_half t p := by
  rw [yLin_eq_Icc M₀ r s_half t hs q, Finset.mem_Icc] at hz
  exact le_trans hz.2 (betaLin_mono M₀ r s_half t hs hqp)

private theorem gt_betaLin_succ_of_mem_yLin_gt {M₀ r s_half t p q z : ℕ} (hs : 1 ≤ s_half)
    (hpq : p < q) (hz : z ∈ yLin M₀ r s_half t q) :
    betaLin M₀ r s_half t (p + 1) + 1 ≤ z := by
  rw [yLin_eq_Icc M₀ r s_half t hs q, Finset.mem_Icc] at hz
  have hle : betaLin M₀ r s_half t (p + 1) ≤ betaLin M₀ r s_half t q :=
    betaLin_mono M₀ r s_half t hs hpq
  omega

private theorem exists_mem_yLin_of_mem_totalGrid {M₀ r s_half w t z : ℕ}
    (hM₀ : 1 ≤ M₀) (hr : 1 ≤ r) (hs : 1 ≤ s_half) (ht : 1 ≤ t)
    (hz : z ∈ Finset.Icc 1 (totalGridSize M₀ r s_half w t)) :
    ∃ p < w * s_half, z ∈ yLin M₀ r s_half t p := by
  obtain ⟨i, hi_mem, j, hj_mem, hz_mem⟩ :=
    (mem_totalGrid_iff_exists_intervalYij hM₀ hr hs ht).mp hz
  obtain ⟨hi1, hiw⟩ := Finset.mem_Icc.mp hi_mem
  obtain ⟨hj1, hjs⟩ := Finset.mem_Icc.mp hj_mem
  let p : ℕ := (j - 1) + s_half * (i - 1)
  have hj_lt : j - 1 < s_half := by omega
  have hp_lt : p < w * s_half := by
    calc
      p < s_half + s_half * (i - 1) := Nat.add_lt_add_right hj_lt _
      _ = (1 + (i - 1)) * s_half := by ring
      _ = i * s_half := by rw [show 1 + (i - 1) = i by omega]
      _ ≤ w * s_half := Nat.mul_le_mul_right s_half hiw
  have hiOf : iOf s_half p = i := by
    dsimp only [iOf, p]
    rw [Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hj_lt, zero_add]
    omega
  have hjOf : jOf s_half p = j := by
    dsimp only [jOf, p]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj_lt]
    omega
  refine ⟨p, hp_lt, ?_⟩
  dsimp only [yLin]
  rwa [hiOf, hjOf]

private theorem exists_mid_index_jOf_eq {s_half p_min p_max j₀ : ℕ}
    (hj₀ : j₀ ∈ Finset.Icc 1 s_half) (hspan : p_min + s_half < p_max) :
    ∃ p₀, p_min < p₀ ∧ p₀ < p_max ∧ jOf s_half p₀ = j₀ := by
  obtain ⟨hj1, hjs⟩ := Finset.mem_Icc.mp hj₀
  have hs : 1 ≤ s_half := le_trans hj1 hjs
  let a : ℕ := (p_min + 1) % s_half
  have ha_lt : a < s_half := Nat.mod_lt (p_min + 1) hs
  let step : ℕ := (j₀ - 1 + s_half - a) % s_half
  have hstep_lt : step < s_half := Nat.mod_lt _ hs
  let p₀ : ℕ := p_min + 1 + step
  refine ⟨p₀, by dsimp only [p₀]; omega, by dsimp only [p₀]; omega, ?_⟩
  have hsum : a + (j₀ - 1 + s_half - a) = j₀ - 1 + s_half := by omega
  have hmod : p₀ % s_half = j₀ - 1 := by
    calc
      p₀ % s_half = (a + ((j₀ - 1 + s_half - a) % s_half) % s_half) % s_half := by
          dsimp only [p₀, step, a]; rw [Nat.add_mod]
      _ = (a % s_half + (j₀ - 1 + s_half - a) % s_half) % s_half := by
          rw [Nat.mod_mod, Nat.mod_eq_of_lt ha_lt]
      _ = (a + (j₀ - 1 + s_half - a)) % s_half := (Nat.add_mod _ _ _).symm
      _ = j₀ - 1 := by rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  dsimp only [jOf]
  rw [hmod]
  omega

end LinearizedIntervals

section LargeProportion

private theorem step_diff_le_quarter_w_baseSize {ε : ℝ} {k M₀ r s_half w t : ℕ}
    (hs_seven : 7 ≤ s_half) (hk : 16 * s_half ≤ k) (hε_qtr : ε < 1 / 4)
    (ht_upper : 4 * r * s_half * t ≤ k) {x : Fin k ↪ ℕ} {a d : ℝ} (hd : 0 < d)
    (hx_Icc : ∀ u : Fin k, 1 ≤ x u ∧ x u ≤ totalGridSize M₀ r s_half w t)
    (hdist : ∀ u : Fin k, |(x u : ℝ) - (a + (u.1 : ℝ) * d)| < ε * d) :
    d ≤ (1 / 4 : ℝ) * (w : ℝ) * (baseSize M₀ r s_half : ℝ) := by
  have hk_112 : 112 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  set N₁ : ℕ := totalGridSize M₀ r s_half w t
  have h0_abs := abs_lt.mp (hdist ⟨0, by omega⟩)
  have hlast_abs := abs_lt.mp (hdist ⟨k - 1, by omega⟩)
  have hx0_lo : (1 : ℝ) ≤ (x ⟨0, by omega⟩ : ℝ) := by exact_mod_cast (hx_Icc ⟨0, by omega⟩).1
  have hxl_hi : (x ⟨k - 1, by omega⟩ : ℝ) ≤ (N₁ : ℝ) := by
    exact_mod_cast (hx_Icc ⟨k - 1, by omega⟩).2
  simp only [Nat.cast_zero, zero_mul, add_zero,
    Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at h0_abs hlast_abs
  have hspan : ((k : ℝ) - 3 / 2) * d ≤ (N₁ : ℝ) := by nlinarith
  have hk_13_16 : (13 / 16 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 3 / 2 := by
    have hkR : (112 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_112
    linarith
  have hd_N1 : 52 * (k : ℝ) * d ≤ 64 * (N₁ : ℝ) := by nlinarith
  have hfour_sum :
      4 * sumBlockLen M₀ r s_half s_half = (3 * s_half + 1) * baseSize M₀ r s_half := by
    have h2 := two_mul_sumBlockLen_full M₀ r s_half
    rw [baseSize_def]
    calc
      4 * sumBlockLen M₀ r s_half s_half = 2 * (2 * sumBlockLen M₀ r s_half s_half) := by ring
      _ = 2 * (s_half * (3 * s_half + 1) * Nat.factorial (r - 1) * M₀) := by rw [h2]
      _ = (3 * s_half + 1) * (2 * s_half * Nat.factorial (r - 1) * M₀) := by ring
  have h64_N1 : 64 * N₁ ≤ 13 * k * w * baseSize M₀ r s_half := by
    dsimp only [N₁]
    rw [totalGridSize_def]
    calc
      64 * (r * w * t * sumBlockLen M₀ r s_half s_half)
        = 4 * r * t * (4 * sumBlockLen M₀ r s_half s_half) * 4 * w := by ring
      _ = 4 * r * t * (4 * (3 * s_half + 1)) * w * baseSize M₀ r s_half := by
          rw [hfour_sum]; ring
      _ ≤ 4 * r * t * (13 * s_half) * w * baseSize M₀ r s_half := by
          have h13 : 4 * (3 * s_half + 1) ≤ 13 * s_half := by omega
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h13))
      _ = 13 * (4 * r * s_half * t) * w * baseSize M₀ r s_half := by ring
      _ ≤ 13 * k * w * baseSize M₀ r s_half :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 13 ht_upper))
  have h64_N1_R : 64 * (N₁ : ℝ) ≤ 13 * (k : ℝ) * (w : ℝ) * (baseSize M₀ r s_half : ℝ) := by
    exact_mod_cast h64_N1
  have hprod : 52 * (k : ℝ) * d ≤ 13 * (k : ℝ) * (w : ℝ) * (baseSize M₀ r s_half : ℝ) :=
    le_trans hd_N1 h64_N1_R
  nlinarith

private theorem w_mul_two_s_half_bounds {ε : ℝ} {k r s_half w : ℕ}
    (hr : 2 ≤ r) (hs : 1 ≤ s_half) (hε₀ : 0 < ε) (hεk : 1 ≤ ε * (k : ℝ))
    (hw_exp : (w : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) /
      (((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)))
    (hexp_eps : Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) ≤ 1 / (5 * ε)) :
    5 * ε * (Nat.factorial (r - 1) : ℝ) * ((w : ℝ) * ((2 * s_half : ℕ) : ℝ)) ≤ 1 ∧
      (w : ℝ) * ((2 * s_half : ℕ) : ℝ) ≤ (1 / 5 : ℝ) * (k : ℝ) := by
  have hs_pos : (0 : ℝ) < ((2 * s_half : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * s_half by omega)
  have hr_fact_ge : 1 ≤ Nat.factorial (r - 1) :=
    le_trans (show 1 ≤ r - 1 by omega) (Nat.self_le_factorial (r - 1))
  have hfact_ge1 : (1 : ℝ) ≤ (Nat.factorial (r - 1) : ℝ) := by exact_mod_cast hr_fact_ge
  have hdenom_pos : 0 < ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ) := by positivity
  have hw_prod_exp :
      (w : ℝ) * (((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) ≤
        Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) :=
    (le_div_iff₀ hdenom_pos).mp hw_exp
  have hw_prod_eps :
      (w : ℝ) * (((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) ≤ 1 / (5 * ε) :=
    le_trans hw_prod_exp hexp_eps
  have hfirst :
      5 * ε * (Nat.factorial (r - 1) : ℝ) * ((w : ℝ) * ((2 * s_half : ℕ) : ℝ)) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hw_prod_eps (by positivity : 0 ≤ 5 * ε)
    have hid : (5 * ε) * (1 / (5 * ε)) = 1 := by field_simp
    linarith
  have hsecond : (w : ℝ) * ((2 * s_half : ℕ) : ℝ) ≤ (1 / 5 : ℝ) * (k : ℝ) := by
    have hws_nn : 0 ≤ (w : ℝ) * ((2 * s_half : ℕ) : ℝ) := by positivity
    have hle1 : 5 * ε * ((w : ℝ) * ((2 * s_half : ℕ) : ℝ)) ≤ 1 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hle1 (by positivity : (0 : ℝ) ≤ (k : ℝ))
    have hmul2 := mul_le_mul_of_nonneg_right hεk hws_nn
    nlinarith
  exact ⟨hfirst, hsecond⟩

private theorem card_yLin_lower_and_step_lt {ε d : ℝ} {k M₀ r s_half w t : ℕ}
    (hr : 2 ≤ r) (hM₀ : 1 ≤ M₀) (hs : 1 ≤ s_half) (ht : 1 ≤ t) (hk_pos : 1 ≤ k)
    (hε_qtr : ε < 1 / 4) (hd : 0 < d)
    (hd_le : d ≤ (1 / 4 : ℝ) * (w : ℝ) * (baseSize M₀ r s_half : ℝ))
    (ht_lower : (3 / 8 : ℝ) * (k : ℝ) / ((2 * s_half : ℕ) : ℝ) ≤ (r : ℝ) * (t : ℝ))
    (hw_ws : (w : ℝ) * ((2 * s_half : ℕ) : ℝ) ≤ (1 / 5 : ℝ) * (k : ℝ)) (p : ℕ) :
    (3 / 16 : ℝ) * ((k : ℝ) / ((2 * s_half : ℕ) : ℝ)) * (baseSize M₀ r s_half : ℝ) <
        ((yLin M₀ r s_half t p).card : ℝ) ∧
      (1 + 2 * ε) * d < ((yLin M₀ r s_half t p).card : ℝ) := by
  have hj_le : jOf s_half p ≤ s_half := (Finset.mem_Icc.mp (jOf_mem_Icc hs p)).2
  have hhalf_lt := half_baseSize_lt_blockLen (r := r) hM₀ hj_le
  have hbase_lt_two_D : baseSize M₀ r s_half < 2 * blockLen M₀ r s_half (jOf s_half p) := by
    rw [baseSize_def]
    calc
      2 * s_half * Nat.factorial (r - 1) * M₀
        = 2 * (s_half * Nat.factorial (r - 1) * M₀) := by ring
      _ < 2 * blockLen M₀ r s_half (jOf s_half p) := by omega
  have hbase_lt_R :
      (baseSize M₀ r s_half : ℝ) / 2 < (blockLen M₀ r s_half (jOf s_half p) : ℝ) := by
    have hR : (baseSize M₀ r s_half : ℝ) < 2 * (blockLen M₀ r s_half (jOf s_half p) : ℝ) := by
      exact_mod_cast hbase_lt_two_D
    linarith
  have hrt_pos : (0 : ℝ) < (r : ℝ) * (t : ℝ) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    positivity
  have hbase_pos : (0 : ℝ) < (baseSize M₀ r s_half : ℝ) := by
    rw [baseSize_def]
    have h1 : 0 < 2 * s_half * Nat.factorial (r - 1) * M₀ :=
      Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos _)) hM₀
    exact_mod_cast h1
  have hcard_R : ((yLin M₀ r s_half t p).card : ℝ) =
      ((r : ℝ) * (t : ℝ)) * (blockLen M₀ r s_half (jOf s_half p) : ℝ) := by
    rw [card_yLin]; push_cast; ring
  have hcard_gt :
      (3 / 16 : ℝ) * ((k : ℝ) / ((2 * s_half : ℕ) : ℝ)) * (baseSize M₀ r s_half : ℝ) <
        ((yLin M₀ r s_half t p).card : ℝ) := by
    have h1 : (3 / 8 : ℝ) * ((k : ℝ) / ((2 * s_half : ℕ) : ℝ)) *
        ((baseSize M₀ r s_half : ℝ) / 2) ≤
        ((r : ℝ) * (t : ℝ)) * ((baseSize M₀ r s_half : ℝ) / 2) := by
      have ht_lower' :
          (3 / 8 : ℝ) * ((k : ℝ) / ((2 * s_half : ℕ) : ℝ)) ≤ (r : ℝ) * (t : ℝ) := by
        linarith [show (3 / 8 : ℝ) * (k : ℝ) / ((2 * s_half : ℕ) : ℝ) =
          (3 / 8 : ℝ) * ((k : ℝ) / ((2 * s_half : ℕ) : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right ht_lower' (by positivity)
    have h2 : ((r : ℝ) * (t : ℝ)) * ((baseSize M₀ r s_half : ℝ) / 2) <
        ((r : ℝ) * (t : ℝ)) * (blockLen M₀ r s_half (jOf s_half p) : ℝ) :=
      mul_lt_mul_of_pos_left hbase_lt_R hrt_pos
    rw [hcard_R]
    linarith
  refine ⟨hcard_gt, ?_⟩
  have hs_pos : (0 : ℝ) < ((2 * s_half : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * s_half by omega)
  have hw_le_div : (w : ℝ) ≤ (1 / 5 : ℝ) * ((k : ℝ) / ((2 * s_half : ℕ) : ℝ)) := by
    rw [show (1 / 5 : ℝ) * ((k : ℝ) / ((2 * s_half : ℕ) : ℝ)) =
      ((1 / 5 : ℝ) * (k : ℝ)) / ((2 * s_half : ℕ) : ℝ) by ring, le_div_iff₀ hs_pos]
    exact hw_ws
  have hk_div_pos : 0 < (k : ℝ) / ((2 * s_half : ℕ) : ℝ) := by
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    positivity
  have hstep_le : (1 + 2 * ε) * d < (3 / 8 : ℝ) * (w : ℝ) * (baseSize M₀ r s_half : ℝ) := by
    have h1 : (1 + 2 * ε) * d < (3 / 2 : ℝ) * d := by nlinarith
    nlinarith
  have hw_bound :
      (3 / 8 : ℝ) * (w : ℝ) * (baseSize M₀ r s_half : ℝ) ≤
        (3 / 40 : ℝ) * ((k : ℝ) / ((2 * s_half : ℕ) : ℝ)) * (baseSize M₀ r s_half : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hw_le_div hbase_pos.le
    linarith
  have hgap :
      (3 / 40 : ℝ) * ((k : ℝ) / ((2 * s_half : ℕ) : ℝ)) * (baseSize M₀ r s_half : ℝ) <
        (3 / 16 : ℝ) * ((k : ℝ) / ((2 * s_half : ℕ) : ℝ)) * (baseSize M₀ r s_half : ℝ) := by
    nlinarith
  linarith

private theorem mem_active_of_between {ε d : ℝ} {k M₀ r s_half w t : ℕ}
    (hs : 1 ≤ s_half) {X : Finset ℕ} {x : Fin k ↪ ℕ}
    (hx_map : Finset.univ.map x = X) (hmono : StrictMono x)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < k),
      (x ⟨i + 1, hi⟩ : ℝ) - (x ⟨i, by omega⟩ : ℝ) < (1 + 2 * ε) * d)
    (hcard_gt : ∀ p, (1 + 2 * ε) * d < ((yLin M₀ r s_half t p).card : ℝ))
    {p_min p_max p : ℕ}
    (hp_max_lt : p_max < w * s_half)
    (hmin_ne : (X ∩ yLin M₀ r s_half t p_min).Nonempty)
    (hmax_ne : (X ∩ yLin M₀ r s_half t p_max).Nonempty)
    (hlo : p_min < p) (hhi : p < p_max) :
    p ∈ (Finset.range (w * s_half)).filter
      (fun q ↦ (X ∩ yLin M₀ r s_half t q).Nonempty) := by
  classical
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, ?_⟩
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨z_lo, hz_lo⟩ := hmin_ne
  obtain ⟨hz_lo_X, hz_lo_Y⟩ := Finset.mem_inter.mp hz_lo
  obtain ⟨u_lo, _, rfl⟩ := Finset.mem_map.mp (hx_map ▸ hz_lo_X)
  obtain ⟨z_hi, hz_hi⟩ := hmax_ne
  obtain ⟨hz_hi_X, hz_hi_Y⟩ := Finset.mem_inter.mp hz_hi
  obtain ⟨u_hi, _, rfl⟩ := Finset.mem_map.mp (hx_map ▸ hz_hi_X)
  have hu_lo_le : x u_lo ≤ betaLin M₀ r s_half t p :=
    le_betaLin_of_mem_yLin_lt hs hlo hz_lo_Y
  have hu_hi_ge : betaLin M₀ r s_half t (p + 1) + 1 ≤ x u_hi :=
    gt_betaLin_succ_of_mem_yLin_gt hs hhi hz_hi_Y
  let S_left : Finset (Fin k) :=
    Finset.univ.filter fun u ↦ x u ≤ betaLin M₀ r s_half t p
  have hS_ne : S_left.Nonempty := ⟨u_lo, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_lo_le⟩⟩
  let u₀ : Fin k := S_left.max' hS_ne
  have hu₀_le : x u₀ ≤ betaLin M₀ r s_half t p :=
    (Finset.mem_filter.mp (Finset.max'_mem S_left hS_ne)).2
  have hu₀_lt_hi : u₀ < u_hi := by
    have hbeta_le := betaLin_mono M₀ r s_half t hs (by omega : p ≤ p + 1)
    by_contra hge
    have hle_x : x u_hi ≤ x u₀ := hmono.monotone (le_of_not_gt hge)
    omega
  have hu₀_succ_lt : u₀.1 + 1 < k := by have := u_hi.2; omega
  let u₁ : Fin k := ⟨u₀.1 + 1, hu₀_succ_lt⟩
  have hu₁_not_mem : u₁ ∉ S_left := by
    intro hmem
    have hle_u := Fin.le_def.mp (Finset.le_max' S_left u₁ hmem)
    dsimp only [u₁] at hle_u
    omega
  have hu₁_gt_beta : betaLin M₀ r s_half t p + 1 ≤ x u₁ := by
    simp only [S_left, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁_not_mem
    omega
  have hu₁_gt_succ : betaLin M₀ r s_half t (p + 1) + 1 ≤ x u₁ := by
    by_contra hle_succ
    have hx_mem_Y : x u₁ ∈ yLin M₀ r s_half t p := by
      rw [yLin_eq_Icc M₀ r s_half t hs p, Finset.mem_Icc]
      exact ⟨hu₁_gt_beta, by omega⟩
    have hx_mem_X : x u₁ ∈ X := hx_map ▸ Finset.mem_map_of_mem x (Finset.mem_univ u₁)
    exact Finset.notMem_empty (x u₁) (hemp ▸ Finset.mem_inter.mpr ⟨hx_mem_X, hx_mem_Y⟩)
  have hbeta_card :
      betaLin M₀ r s_half t (p + 1) =
        betaLin M₀ r s_half t p + (yLin M₀ r s_half t p).card := by
    rw [betaLin_succ M₀ r s_half t hs p, card_yLin]
  have hjump_nat : (yLin M₀ r s_half t p).card + 1 + x u₀ ≤ x u₁ := by omega
  have hjump_R :
      ((yLin M₀ r s_half t p).card : ℝ) + 1 ≤ (x u₁ : ℝ) - (x u₀ : ℝ) := by
    have hR : ((yLin M₀ r s_half t p).card : ℝ) + 1 + (x u₀ : ℝ) ≤ (x u₁ : ℝ) := by
      exact_mod_cast hjump_nat
    linarith
  have hstep_u₀ := hstep u₀.1 hu₀_succ_lt
  have hu₀_eq : (⟨u₀.1, by omega⟩ : Fin k) = u₀ := Fin.ext rfl
  rw [hu₀_eq] at hstep_u₀
  linarith [hcard_gt p]

private theorem middle_interval_slice_and_bound {ε a d : ℝ} {k M₀ r s_half t : ℕ}
    (hs : 1 ≤ s_half) (hε_qtr : ε < 1 / 4) (hd : 0 < d) {X : Finset ℕ} {x : Fin k ↪ ℕ}
    (hx_map : Finset.univ.map x = X) (hmono : StrictMono x)
    (hdist : ∀ u : Fin k, |(x u : ℝ) - (a + (u.1 : ℝ) * d)| < ε * d)
    {p_min p_max p : ℕ}
    (hmin_ne : (X ∩ yLin M₀ r s_half t p_min).Nonempty)
    (hmax_ne : (X ∩ yLin M₀ r s_half t p_max).Nonempty)
    (hp_ne : (X ∩ yLin M₀ r s_half t p).Nonempty)
    (hlo : p_min < p) (hhi : p < p_max) :
    ((yLin M₀ r s_half t p).card : ℝ) <
        (5 / 2 : ℝ) * ((X ∩ yLin M₀ r s_half t p).card : ℝ) * d ∧
      ∃ h : ℕ, ∀ u < (X ∩ yLin M₀ r s_half t p).card,
        ∃ hlt : h + u < k, x ⟨h + u, hlt⟩ ∈ X ∩ yLin M₀ r s_half t p := by
  let Y := yLin M₀ r s_half t p
  let b := (X ∩ Y).card
  let S_p : Finset (Fin k) := Finset.univ.filter fun u ↦ x u ∈ Y
  have hmap_S : S_p.image x = X ∩ Y := by
    ext z
    simp only [S_p, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter, ← hx_map, Finset.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, rfl⟩, hu⟩
    · rintro ⟨⟨u, rfl⟩, hz⟩; exact ⟨u, hz, rfl⟩
  have hcard_S : S_p.card = b := by
    dsimp only [b]
    rw [← hmap_S, Finset.card_image_of_injective S_p x.injective]
  have hb_pos : 1 ≤ b := Finset.card_pos.mpr hp_ne
  have hS_ne : S_p.Nonempty := Finset.card_pos.mp (by omega)
  let lo : Fin k := S_p.min' hS_ne
  let hi : Fin k := S_p.max' hS_ne
  have hlo_mem_Y : x lo ∈ Y := (Finset.mem_filter.mp (Finset.min'_mem S_p hS_ne)).2
  have hhi_mem_Y : x hi ∈ Y := (Finset.mem_filter.mp (Finset.max'_mem S_p hS_ne)).2
  have hY_Icc : Y = Finset.Icc (betaLin M₀ r s_half t p + 1) (betaLin M₀ r s_half t (p + 1)) :=
    yLin_eq_Icc M₀ r s_half t hs p
  have hmem_S_iff : ∀ u : Fin k, u ∈ S_p ↔ lo.1 ≤ u.1 ∧ u.1 ≤ hi.1 := by
    intro u
    constructor
    · intro hu
      exact ⟨Fin.le_def.mp (Finset.min'_le S_p u hu), Fin.le_def.mp (Finset.le_max' S_p u hu)⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨hlo_A, _⟩ := Finset.mem_Icc.mp (hY_Icc ▸ hlo_mem_Y)
      obtain ⟨_, hhi_B⟩ := Finset.mem_Icc.mp (hY_Icc ▸ hhi_mem_Y)
      have hx1 : x lo ≤ x u := hmono.monotone (Fin.le_def.mpr h1)
      have hx2 : x u ≤ x hi := hmono.monotone (Fin.le_def.mpr h2)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      rw [hY_Icc, Finset.mem_Icc]
      exact ⟨by omega, by omega⟩
  have hlo_le_hi : lo.1 ≤ hi.1 :=
    Fin.le_def.mp (Finset.min'_le S_p hi (Finset.max'_mem S_p hS_ne))
  have hb_eq : b = hi.1 + 1 - lo.1 := by
    have hhi_lt : hi.1 < k := hi.2
    have hS_val : S_p.image Fin.val = Finset.Icc lo.1 hi.1 := by
      ext m
      simp only [Finset.mem_image, Finset.mem_Icc, hmem_S_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · rintro ⟨h1, h2⟩; exact ⟨⟨m, by omega⟩, ⟨h1, h2⟩, rfl⟩
    rw [← hcard_S, ← Finset.card_image_of_injective S_p Fin.val_injective, hS_val, Nat.card_Icc]
  obtain ⟨z_min, hz_min⟩ := hmin_ne
  obtain ⟨hz_min_X, hz_min_Y⟩ := Finset.mem_inter.mp hz_min
  obtain ⟨u_min, _, rfl⟩ := Finset.mem_map.mp (hx_map ▸ hz_min_X)
  have hu_min_lt_lo : u_min < lo := by
    have h1 := le_betaLin_of_mem_yLin_lt hs hlo hz_min_Y
    have h2 := (Finset.mem_Icc.mp (hY_Icc ▸ hlo_mem_Y)).1
    by_contra hge
    have hx_le := hmono.monotone (le_of_not_gt hge)
    omega
  have hlo_pos : 1 ≤ lo.1 := by omega
  obtain ⟨z_max, hz_max⟩ := hmax_ne
  obtain ⟨hz_max_X, hz_max_Y⟩ := Finset.mem_inter.mp hz_max
  obtain ⟨u_max, _, rfl⟩ := Finset.mem_map.mp (hx_map ▸ hz_max_X)
  have hhi_lt_max : hi < u_max := by
    have h1 := gt_betaLin_succ_of_mem_yLin_gt hs hhi hz_max_Y
    have h2 := (Finset.mem_Icc.mp (hY_Icc ▸ hhi_mem_Y)).2
    by_contra hge
    have hx_le := hmono.monotone (le_of_not_gt hge)
    omega
  have hhi_succ_lt : hi.1 + 1 < k := by have := u_max.2; omega
  let u_prev : Fin k := ⟨lo.1 - 1, by omega⟩
  let u_next : Fin k := ⟨hi.1 + 1, hhi_succ_lt⟩
  have hprev_le : x u_prev ≤ betaLin M₀ r s_half t p := by
    by_contra hgt
    have hx_lt_lo : x u_prev < x lo := hmono (show u_prev < lo by exact Fin.lt_def.mpr (by
      dsimp only [u_prev]; omega))
    have hlo_hi := (Finset.mem_Icc.mp (hY_Icc ▸ hlo_mem_Y)).2
    have hmem_Y : x u_prev ∈ Y := by
      rw [hY_Icc, Finset.mem_Icc]; exact ⟨by omega, by omega⟩
    have hmem_S : u_prev ∈ S_p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_Y⟩
    have hle := (hmem_S_iff u_prev).mp hmem_S
    dsimp only [u_prev] at hle
    omega
  have hnext_ge : betaLin M₀ r s_half t (p + 1) + 1 ≤ x u_next := by
    by_contra hlt
    have hx_gt_hi : x hi < x u_next := hmono (show hi < u_next by exact Fin.lt_def.mpr (by
      dsimp only [u_next]; omega))
    have hhi_lo := (Finset.mem_Icc.mp (hY_Icc ▸ hhi_mem_Y)).1
    have hmem_Y : x u_next ∈ Y := by
      rw [hY_Icc, Finset.mem_Icc]; exact ⟨by omega, by omega⟩
    have hmem_S : u_next ∈ S_p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_Y⟩
    have hle := (hmem_S_iff u_next).mp hmem_S
    dsimp only [u_next] at hle
    omega
  have hbeta_card :
      betaLin M₀ r s_half t (p + 1) = betaLin M₀ r s_half t p + Y.card := by
    dsimp only [Y]; rw [betaLin_succ M₀ r s_half t hs p, card_yLin]
  have hspan_nat : Y.card + 1 + x u_prev ≤ x u_next := by omega
  have hspan_R : (Y.card : ℝ) + 1 ≤ (x u_next : ℝ) - (x u_prev : ℝ) := by
    have hR : (Y.card : ℝ) + 1 + (x u_prev : ℝ) ≤ (x u_next : ℝ) := by exact_mod_cast hspan_nat
    linarith
  have hd_prev := abs_lt.mp (hdist u_prev)
  have hd_next := abs_lt.mp (hdist u_next)
  have hidx_diff : (u_next.1 : ℝ) - (u_prev.1 : ℝ) = (b : ℝ) + 1 := by
    have hnat : u_next.1 = u_prev.1 + (b + 1) := by
      dsimp only [u_next, u_prev]; omega
    have hR : (u_next.1 : ℝ) = (u_prev.1 : ℝ) + ((b : ℝ) + 1) := by exact_mod_cast hnat
    linarith
  have hdiff_lt : (x u_next : ℝ) - (x u_prev : ℝ) < ((b : ℝ) + 1 + 2 * ε) * d := by nlinarith
  have hb_R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
  have hbound : (Y.card : ℝ) < (5 / 2 : ℝ) * (b : ℝ) * d := by nlinarith
  refine ⟨hbound, lo.1, fun u hu ↦ ?_⟩
  have hu_b : u < b := hu
  have hlt_k : lo.1 + u < k := by omega
  have hmem_u : (⟨lo.1 + u, hlt_k⟩ : Fin k) ∈ S_p :=
    (hmem_S_iff ⟨lo.1 + u, hlt_k⟩).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
  exact ⟨hlt_k, Finset.mem_inter.mpr
    ⟨hx_map ▸ Finset.mem_map_of_mem x (Finset.mem_univ _), (Finset.mem_filter.mp hmem_u).2⟩⟩

private theorem card_inter_yLin_le_of_far {ε a d : ℝ} {k M₀ r s_half w t : ℕ}
    (hr : 2 ≤ r) (hM₀ : 1 ≤ M₀) (hs_seven : 7 ≤ s_half) (hε₀ : 0 < ε) (hd : 0 < d)
    (hd_le : d ≤ (1 / 4 : ℝ) * (w : ℝ) * (baseSize M₀ r s_half : ℝ))
    (hw_eps : 5 * ε * (Nat.factorial (r - 1) : ℝ) * ((w : ℝ) * ((2 * s_half : ℕ) : ℝ)) ≤ 1)
    {φ₀ : ℕ → Fin (r - 1)} {c : Fin r} {X : Finset ℕ} {x : Fin k ↪ ℕ}
    (hdist : ∀ u : Fin k, |(x u : ℝ) - (a + (u.1 : ℝ) * d)| < ε * d)
    (hX_col : ∀ z ∈ X, inductiveColoring M₀ r s_half t hr φ₀ z = c)
    {p₀ j₀ : ℕ} (hp₀_lt : p₀ < w * s_half) (hj₀_mem : j₀ ∈ Finset.Icc 1 s_half)
    (hj₀_eq : jOf s_half p₀ = j₀)
    (hfar : ∀ m : ℤ,
      (baseSize M₀ r s_half : ℝ) /
        (2 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) ≤
        |d - (m : ℝ) * (blockLen M₀ r s_half j₀ : ℝ) / (Nat.factorial (r - 1) : ℝ)|)
    {h : ℕ} (hslice : ∀ u < (X ∩ yLin M₀ r s_half t p₀).card,
      ∃ hlt : h + u < k, x ⟨h + u, hlt⟩ ∈ X ∩ yLin M₀ r s_half t p₀) :
    ((X ∩ yLin M₀ r s_half t p₀).card : ℝ) ≤
      12 * ((2 * s_half : ℕ) : ℝ) * (r : ℝ) * (Nat.factorial r : ℝ) := by
  have hs1 : 1 ≤ s_half := by omega
  obtain ⟨hj1, hjs⟩ := Finset.mem_Icc.mp hj₀_mem
  have hi1 : 1 ≤ iOf s_half p₀ := (Finset.mem_Icc.mp (iOf_mem_Icc hs1 hp₀_lt)).1
  set i₀ := iOf s_half p₀
  set D := blockLen M₀ r s_half j₀
  let ℓ := (X ∩ yLin M₀ r s_half t p₀).card
  have hyLin_eq : yLin M₀ r s_half t p₀ = intervalYij M₀ r s_half t i₀ j₀ := by
    dsimp only [yLin, i₀]; rw [hj₀_eq]
  obtain ⟨χ', hχ'_alt, hχ'_one⟩ :=
    exists_alternateLabelingNat_on_intervalYij (t := t) hM₀ hr hi1 hj1 hjs φ₀ c
  obtain ⟨χ, hχ_real, hχ_eq⟩ := isAlternateLabelingNat_iff.mp hχ'_alt
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast blockLen_pos (j := j₀) hM₀
  have hs_pos : (0 : ℝ) < ((2 * s_half : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * s_half by omega)
  have hrfact_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hr1fact_pos : (0 : ℝ) < (Nat.factorial (r - 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (r - 1)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hrfact_split : (Nat.factorial r : ℝ) = (r : ℝ) * (Nat.factorial (r - 1) : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : r ≠ 0)).symm
  set δ : ℝ := 1 / (4 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial r : ℝ))
  have hδ₀ : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / (2 * (r : ℝ) * ((r : ℝ) + 1)) := by
    have hr_pred_le : r - 1 ≤ Nat.factorial (r - 1) := Nat.self_le_factorial (r - 1)
    have hrr1_le : r * (r - 1) ≤ Nat.factorial r := by
      calc
        r * (r - 1) ≤ r * Nat.factorial (r - 1) := Nat.mul_le_mul_left r hr_pred_le
        _ = Nat.factorial r := Nat.mul_factorial_pred (by omega : r ≠ 0)
    have hnat_bound : 2 * r * (r + 1) ≤ 4 * (2 * s_half) * Nat.factorial r := by
      have h1 : 2 * r * (r + 1) ≤ 6 * (r * (r - 1)) := by
        have h3 : r + 1 ≤ 3 * (r - 1) := by omega
        calc
          2 * r * (r + 1) ≤ 2 * r * (3 * (r - 1)) := Nat.mul_le_mul_left _ h3
          _ = 6 * (r * (r - 1)) := by ring
      have h2 : 6 * (r * (r - 1)) ≤ 6 * Nat.factorial r := Nat.mul_le_mul_left 6 hrr1_le
      have h3 : 6 * Nat.factorial r ≤ 4 * (2 * s_half) * Nat.factorial r :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hR_bound :
        2 * (r : ℝ) * ((r : ℝ) + 1) ≤ 4 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial r : ℝ) := by
      exact_mod_cast hnat_bound
    exact one_div_le_one_div_of_le (by positivity) hR_bound
  have hδrD : δ * (r : ℝ) * (D : ℝ) =
      (D : ℝ) / (4 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) := by
    dsimp only [δ]
    rw [hrfact_split]
    field_simp
  have hd_avoid : ∀ (i : ℤ) (q : ℕ), 1 ≤ q → q ≤ r →
      ¬ (((i : ℝ) / (q : ℝ) - δ) * (r : ℝ) * (D : ℝ) < d ∧
        d < ((i : ℝ) / (q : ℝ) + δ) * (r : ℝ) * (D : ℝ)) := by
    intro i q hq1 hqr ⟨hlo_d, hhi_d⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hq_dvd : q ∣ Nat.factorial r := Nat.dvd_factorial hq1 hqr
    let cq : ℕ := Nat.factorial r / q
    have hq_cq : (q : ℝ) * (cq : ℝ) = (r : ℝ) * (Nat.factorial (r - 1) : ℝ) := by
      have hnat : q * cq = r * Nat.factorial (r - 1) := by
        dsimp only [cq]
        rw [Nat.mul_div_cancel' hq_dvd, ← Nat.mul_factorial_pred (by omega : r ≠ 0)]
      exact_mod_cast hnat
    let m : ℤ := i * (cq : ℤ)
    have hfrac_eq : (i : ℝ) / (q : ℝ) * (r : ℝ) * (D : ℝ) =
        (m : ℝ) * (D : ℝ) / (Nat.factorial (r - 1) : ℝ) := by
      rw [show (i : ℝ) / (q : ℝ) * (r : ℝ) * (D : ℝ) =
        ((i : ℝ) * (r : ℝ) * (D : ℝ)) / (q : ℝ) by ring,
        div_eq_div_iff hq_pos.ne' hr1fact_pos.ne']
      dsimp only [m]
      push_cast
      calc
        (i : ℝ) * (r : ℝ) * (D : ℝ) * (Nat.factorial (r - 1) : ℝ)
          = (i : ℝ) * (D : ℝ) * ((r : ℝ) * (Nat.factorial (r - 1) : ℝ)) := by ring
        _ = (i : ℝ) * (D : ℝ) * ((q : ℝ) * (cq : ℝ)) := by rw [← hq_cq]
        _ = (i : ℝ) * (cq : ℝ) * (D : ℝ) * (q : ℝ) := by ring
    have habs_lt : |d - (m : ℝ) * (D : ℝ) / (Nat.factorial (r - 1) : ℝ)| <
        δ * (r : ℝ) * (D : ℝ) := by
      rw [← hfrac_eq, abs_lt]
      constructor <;> nlinarith
    have hD_le_N₀ : (D : ℝ) ≤ (baseSize M₀ r s_half : ℝ) := by
      exact_mod_cast blockLen_le_baseSize (M₀ := M₀) (r := r) hj1 hs1
    have hN₀_pos : (0 : ℝ) < (baseSize M₀ r s_half : ℝ) := lt_of_lt_of_le hD_pos hD_le_N₀
    have hrad_lt : δ * (r : ℝ) * (D : ℝ) <
        (baseSize M₀ r s_half : ℝ) /
          (2 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) := by
      rw [hδrD]
      have h1 : (D : ℝ) / (4 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) ≤
          (baseSize M₀ r s_half : ℝ) /
            (4 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) :=
        div_le_div_of_nonneg_right hD_le_N₀ (by positivity)
      have h2 : (baseSize M₀ r s_half : ℝ) /
            (4 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) <
          (baseSize M₀ r s_half : ℝ) /
            (2 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) := by
        have hden_pos : 0 < ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ) := by positivity
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact lt_of_le_of_lt h1 h2
    linarith [hfar m]
  have heps_d_le : ε * d ≤ δ * (r : ℝ) * (D : ℝ) := by
    have hhalf_lt := half_baseSize_lt_blockLen (r := r) hM₀ hjs
    have hN₀_lt_2D : (baseSize M₀ r s_half : ℝ) < 2 * (D : ℝ) := by
      have hnat : baseSize M₀ r s_half < 2 * D := by
        dsimp only [D]
        rw [baseSize_def]
        calc
          2 * s_half * Nat.factorial (r - 1) * M₀
            = 2 * (s_half * Nat.factorial (r - 1) * M₀) := by ring
          _ < 2 * blockLen M₀ r s_half j₀ := by omega
      exact_mod_cast hnat
    have heps_w : ε * (w : ℝ) ≤
        1 / (5 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h1 : ε * d ≤ (1 / 4 : ℝ) * (ε * (w : ℝ)) * (baseSize M₀ r s_half : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hd_le hε₀.le
      linarith
    have h2 : (1 / 4 : ℝ) * (ε * (w : ℝ)) * (baseSize M₀ r s_half : ℝ) ≤
        (baseSize M₀ r s_half : ℝ) /
          (20 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right heps_w
        (by positivity : (0 : ℝ) ≤ (baseSize M₀ r s_half : ℝ))
      have hid : 1 / (5 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) *
          (baseSize M₀ r s_half : ℝ) * (1 / 4 : ℝ) =
          (baseSize M₀ r s_half : ℝ) /
            (20 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) := by ring
      linarith
    rw [hδrD]
    have h3 : (baseSize M₀ r s_half : ℝ) /
          (20 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) ≤
        (D : ℝ) / (4 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) := by
      have hden_pos : 0 < ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ) := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact le_trans h1 (le_trans h2 h3)
  set β := betaOffset M₀ r s_half t i₀ j₀
  let idxOf : Fin ℓ → Fin k := fun u ↦ ⟨h + u.1, (hslice u.1 u.2).choose⟩
  let pts : Fin ℓ → ℝ := fun u ↦ ((x (idxOf u) - β : ℕ) : ℝ)
  have htrans : ∃ y : Fin ℓ → ℝ, ∀ u : Fin ℓ,
      |y u - ((a - (β : ℝ) + (h : ℝ) * d) + (u.1 : ℝ) * d)| < δ * (r : ℝ) * (D : ℝ) ∧
        χ (y u) = 1 := by
    refine ⟨pts, fun u ↦ ?_⟩
    obtain ⟨hmem_X, hmem_Y'⟩ := Finset.mem_inter.mp (hslice u.1 u.2).choose_spec
    have hmem_Y : x (idxOf u) ∈ intervalYij M₀ r s_half t i₀ j₀ :=
      Eq.mp (congrArg (fun S ↦ x (idxOf u) ∈ S) hyLin_eq) hmem_Y'
    have hmem_Icc := Finset.mem_Icc.mp (intervalYij_def M₀ r s_half t i₀ j₀ ▸ hmem_Y)
    have hβ_le : β ≤ x (idxOf u) := by dsimp only [β] at *; omega
    have hshift_Icc : x (idxOf u) - β ∈ Finset.Icc 1 (r * t * D) := by
      rw [Finset.mem_Icc]
      dsimp only [β, D] at *
      exact ⟨by omega, by omega⟩
    refine ⟨?_, ?_⟩
    · dsimp only [pts]
      rw [Nat.cast_sub hβ_le]
      have hid : (x (idxOf u) : ℝ) - (β : ℝ) -
          ((a - (β : ℝ) + (h : ℝ) * d) + (u.1 : ℝ) * d) =
          (x (idxOf u) : ℝ) - (a + ((idxOf u).1 : ℝ) * d) := by
        dsimp only [idxOf]; push_cast; ring
      rw [hid]
      exact lt_of_lt_of_le (hdist (idxOf u)) heps_d_le
    · dsimp only [pts]
      rw [← hχ_eq _ hshift_Icc]
      exact hχ'_one _ hmem_Y (hX_col _ hmem_X)
  have hlen := length_le_of_alternateLabeling_transversal
    (by omega : 1 ≤ r) hD_pos hδ₀ hδ_le hχ_real hd_avoid htrans
  have hrhs : 3 * (r : ℝ) / δ =
      12 * ((2 * s_half : ℕ) : ℝ) * (r : ℝ) * (Nat.factorial r : ℝ) := by
    dsimp only [δ]; field_simp; ring
  rwa [hrhs] at hlen

/-- Large-proportion interval: any monochromatic `AP_k(ε)` subset `X ⊆ [1, N₁]` under
`inductiveColoring` meets at least one interval `intervalYij M₀ r s_half t i₁ j₁`
(`1 ≤ i₁ ≤ w`, `1 ≤ j₁ ≤ s_half`) in at least `k / (2 * s_half)` elements. -/
theorem exists_intervalYij_inter_card_ge {ε : ℝ} {k M₀ r s_half w t : ℕ}
    (hr : 2 ≤ r) (hM₀ : 1 ≤ M₀) (hs_lcm : lcmThreshold ≤ s_half) (hs_seven : 7 ≤ s_half)
    (hw : 1 ≤ w) (ht : 1 ≤ t) (hk : 16 * s_half ≤ k)
    (hε₀ : 0 < ε) (hε_top : ε < 1 / (2 * (r : ℝ))) (hεk : 1 ≤ ε * (k : ℝ))
    (ht_upper : 4 * r * s_half * t ≤ k)
    (ht_lower : (3 / 8 : ℝ) * (k : ℝ) / ((2 * s_half : ℕ) : ℝ) ≤ (r : ℝ) * (t : ℝ))
    (hw_exp : (w : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) /
      (((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)))
    (hexp_eps : Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) ≤ 1 / (5 * ε))
    (hk_special : 12 * ((2 * s_half : ℕ) : ℝ) * (r : ℝ) * (Nat.factorial r : ℝ) <
      (3 / 2 : ℝ) * ε * (Nat.factorial (r - 1) : ℝ) * (k : ℝ))
    {φ₀ : ℕ → Fin (r - 1)} {c : Fin r} {X : Finset ℕ}
    (hX_sub : X ⊆ Finset.Icc 1 (totalGridSize M₀ r s_half w t))
    (hX_ap : IsApproxArithProg ε k X)
    (hX_col : ∀ x ∈ X, inductiveColoring M₀ r s_half t hr φ₀ x = c) :
    ∃ i₁ ∈ Finset.Icc 1 w, ∃ j₁ ∈ Finset.Icc 1 s_half,
      (k : ℝ) / ((2 * s_half : ℕ) : ℝ) ≤
        ((X ∩ intervalYij M₀ r s_half t i₁ j₁).card : ℝ) := by
  classical
  have hs1 : 1 ≤ s_half := by omega
  have hr1 : 1 ≤ r := by omega
  have hk1 : 1 ≤ k := by omega
  have hε_qtr : ε < 1 / 4 := by
    have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    exact lt_of_lt_of_le hε_top (one_div_le_one_div_of_le (by norm_num) (by linarith))
  obtain ⟨x, hx_map, a, d, hd, hdist⟩ := isApproxArithProg_iff.mp hX_ap
  obtain ⟨hmono, hstep_both⟩ := isApproxArithProg_strictMono_of_le_half (by linarith) hd hdist
  have hstep : ∀ (i : ℕ) (hi : i + 1 < k),
      (x ⟨i + 1, hi⟩ : ℝ) - (x ⟨i, by omega⟩ : ℝ) < (1 + 2 * ε) * d :=
    fun i hi ↦ (hstep_both i hi).2
  have hx_mem_X : ∀ u : Fin k, x u ∈ X :=
    fun u ↦ hx_map ▸ Finset.mem_map_of_mem x (Finset.mem_univ u)
  have hx_Icc : ∀ u : Fin k, 1 ≤ x u ∧ x u ≤ totalGridSize M₀ r s_half w t :=
    fun u ↦ Finset.mem_Icc.mp (hX_sub (hx_mem_X u))
  have hd_qtr : d ≤ (1 / 4 : ℝ) * (w : ℝ) * (baseSize M₀ r s_half : ℝ) :=
    step_diff_le_quarter_w_baseSize hs_seven hk hε_qtr ht_upper hd hx_Icc hdist
  obtain ⟨hw_eps, hw_ws⟩ := w_mul_two_s_half_bounds hr hs1 hε₀ hεk hw_exp hexp_eps
  have hyLin_bounds :=
    card_yLin_lower_and_step_lt hr hM₀ hs1 ht hk1 hε_qtr hd hd_qtr ht_lower hw_ws
  let I : Finset ℕ := (Finset.range (w * s_half)).filter
    fun p ↦ (X ∩ yLin M₀ r s_half t p).Nonempty
  have hI_ne : I.Nonempty := by
    obtain ⟨p₀, hp₀_lt, hp₀_Y⟩ :=
      exists_mem_yLin_of_mem_totalGrid hM₀ hr1 hs1 ht (hX_sub (hx_mem_X ⟨0, hk1⟩))
    exact ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp₀_lt,
      ⟨x ⟨0, hk1⟩, Finset.mem_inter.mpr ⟨hx_mem_X ⟨0, hk1⟩, hp₀_Y⟩⟩⟩⟩
  set p_min := I.min' hI_ne
  set p_max := I.max' hI_ne
  have hp_min_mem : p_min ∈ I := Finset.min'_mem I hI_ne
  have hp_max_mem : p_max ∈ I := Finset.max'_mem I hI_ne
  have hp_max_lt : p_max < w * s_half := Finset.mem_range.mp (Finset.mem_filter.mp hp_max_mem).1
  have hmin_ne : (X ∩ yLin M₀ r s_half t p_min).Nonempty := (Finset.mem_filter.mp hp_min_mem).2
  have hmax_ne : (X ∩ yLin M₀ r s_half t p_max).Nonempty := (Finset.mem_filter.mp hp_max_mem).2
  suffices hex_p : ∃ p₁ < w * s_half,
      (k : ℝ) / ((2 * s_half : ℕ) : ℝ) ≤ ((X ∩ yLin M₀ r s_half t p₁).card : ℝ) by
    obtain ⟨p₁, hp₁_lt, hp₁_ge⟩ := hex_p
    exact ⟨iOf s_half p₁, iOf_mem_Icc hs1 hp₁_lt, jOf s_half p₁, jOf_mem_Icc hs1 p₁, hp₁_ge⟩
  by_cases hI_small : I.card ≤ s_half + 1
  · have hX_card : X.card = k := by rw [← hx_map, Finset.card_map, Finset.card_fin]
    have hX_sub_biU : X ⊆ I.biUnion (fun p ↦ X ∩ yLin M₀ r s_half t p) := by
      intro z hz
      obtain ⟨p, hp_lt, hp_Y⟩ := exists_mem_yLin_of_mem_totalGrid hM₀ hr1 hs1 ht (hX_sub hz)
      have hz_inter : z ∈ X ∩ yLin M₀ r s_half t p := Finset.mem_inter.mpr ⟨hz, hp_Y⟩
      exact Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, ⟨z, hz_inter⟩⟩, hz_inter⟩
    have hsum_ge : k ≤ ∑ p ∈ I, (X ∩ yLin M₀ r s_half t p).card := by
      calc
        k = X.card := hX_card.symm
        _ ≤ (I.biUnion (fun p ↦ X ∩ yLin M₀ r s_half t p)).card := Finset.card_le_card hX_sub_biU
        _ ≤ ∑ p ∈ I, (X ∩ yLin M₀ r s_half t p).card := Finset.card_biUnion_le
    have hsum_R : (k : ℝ) ≤ ∑ p ∈ I, ((X ∩ yLin M₀ r s_half t p).card : ℝ) := by
      exact_mod_cast hsum_ge
    have hI_le_2s : (I.card : ℝ) ≤ ((2 * s_half : ℕ) : ℝ) := by
      exact_mod_cast (show I.card ≤ 2 * s_half by omega)
    have hex_p1 : ∃ p₁ ∈ I,
        (k : ℝ) / ((2 * s_half : ℕ) : ℝ) ≤ ((X ∩ yLin M₀ r s_half t p₁).card : ℝ) := by
      by_contra hall_lt
      push Not at hall_lt
      have hsum_lt :
          ∑ p ∈ I, ((X ∩ yLin M₀ r s_half t p).card : ℝ) <
            ∑ _ ∈ I, (k : ℝ) / ((2 * s_half : ℕ) : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hI_ne hall_lt
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
      have hmul_le :
          (I.card : ℝ) * ((k : ℝ) / ((2 * s_half : ℕ) : ℝ)) ≤ (k : ℝ) := by
        have hs_pos : (0 : ℝ) < ((2 * s_half : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < 2 * s_half by omega)
        have h1 := mul_le_mul_of_nonneg_right hI_le_2s
          (by positivity : 0 ≤ (k : ℝ) / ((2 * s_half : ℕ) : ℝ))
        have hid : ((2 * s_half : ℕ) : ℝ) * ((k : ℝ) / ((2 * s_half : ℕ) : ℝ)) = (k : ℝ) :=
          mul_div_cancel₀ _ hs_pos.ne'
        linarith
      linarith
    obtain ⟨p₁, hp₁_I, hp₁_ge⟩ := hex_p1
    exact ⟨p₁, Finset.mem_range.mp (Finset.mem_filter.mp hp₁_I).1, hp₁_ge⟩
  · have hI_sub_Icc : I ⊆ Finset.Icc p_min p_max := fun p hp ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le I p hp, Finset.le_max' I p hp⟩
    have hcard_Icc : I.card ≤ p_max + 1 - p_min := by
      have hle := Finset.card_le_card hI_sub_Icc
      rwa [Nat.card_Icc] at hle
    have hspan_I : p_min + s_half < p_max := by omega
    have hs_pos : (0 : ℝ) < ((2 * s_half : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * s_half by omega)
    have hN₀_pos : (0 : ℝ) < (baseSize M₀ r s_half : ℝ) := by
      rw [baseSize_def]
      have h1 : 0 < 2 * s_half * Nat.factorial (r - 1) * M₀ :=
        Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos _)) hM₀
      exact_mod_cast h1
    by_cases hd_small :
        d ≤ (baseSize M₀ r s_half : ℝ) /
          (((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ))
    · let p₁ : ℕ := p_min + 1
      have hp₁_lo : p_min < p₁ := by dsimp only [p₁]; omega
      have hp₁_hi : p₁ < p_max := by dsimp only [p₁]; omega
      have hp₁_I := mem_active_of_between hs1 hx_map hmono hstep
        (fun q ↦ (hyLin_bounds q).2) hp_max_lt hmin_ne hmax_ne hp₁_lo hp₁_hi
      have hp₁_ne : (X ∩ yLin M₀ r s_half t p₁).Nonempty := (Finset.mem_filter.mp hp₁_I).2
      obtain ⟨hmid, _, _⟩ := middle_interval_slice_and_bound hs1 hε_qtr hd hx_map hmono hdist
        hmin_ne hmax_ne hp₁_ne hp₁_lo hp₁_hi
      have hcard_lo := (hyLin_bounds p₁).1
      have hfact_ge1 : (1 : ℝ) ≤ (Nat.factorial (r - 1) : ℝ) := by
        exact_mod_cast Nat.factorial_pos (r - 1)
      have hd_le_div : d ≤ (baseSize M₀ r s_half : ℝ) / ((2 * s_half : ℕ) : ℝ) :=
        le_trans hd_small (div_le_div_of_nonneg_left hN₀_pos.le hs_pos
          (le_mul_of_one_le_right hs_pos.le hfact_ge1))
      set b := (X ∩ yLin M₀ r s_half t p₁).card
      have hb_nn : (0 : ℝ) ≤ (b : ℝ) := by positivity
      have hprod_le :
          (5 / 2 : ℝ) * (b : ℝ) * d ≤
            (5 / 2 : ℝ) * (b : ℝ) * ((baseSize M₀ r s_half : ℝ) / ((2 * s_half : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hd_le_div (by positivity)
      have hineq :
          ((3 / 16 : ℝ) * (k : ℝ)) * ((baseSize M₀ r s_half : ℝ) / ((2 * s_half : ℕ) : ℝ)) <
            ((5 / 2 : ℝ) * (b : ℝ)) * ((baseSize M₀ r s_half : ℝ) / ((2 * s_half : ℕ) : ℝ)) := by
        have hid :
            (3 / 16 : ℝ) * ((k : ℝ) / ((2 * s_half : ℕ) : ℝ)) * (baseSize M₀ r s_half : ℝ) =
              ((3 / 16 : ℝ) * (k : ℝ)) *
                ((baseSize M₀ r s_half : ℝ) / ((2 * s_half : ℕ) : ℝ)) := by
          ring
        linarith
      have hdiv_pos : 0 < (baseSize M₀ r s_half : ℝ) / ((2 * s_half : ℕ) : ℝ) := by positivity
      have hk_3_40 : (3 / 40 : ℝ) * (k : ℝ) < (b : ℝ) := by
        have hlt := lt_of_mul_lt_mul_right hineq hdiv_pos.le
        linarith
      have hs14 : (14 : ℝ) ≤ ((2 * s_half : ℕ) : ℝ) := by
        exact_mod_cast (show 14 ≤ 2 * s_half by omega)
      have hk_div_le : (k : ℝ) / ((2 * s_half : ℕ) : ℝ) ≤ (3 / 40 : ℝ) * (k : ℝ) := by
        rw [div_le_iff₀ hs_pos]
        have hm := mul_le_mul_of_nonneg_left hs14
          (by positivity : 0 ≤ (3 / 40 : ℝ) * (k : ℝ))
        linarith
      exact ⟨p₁, by omega, le_of_lt (lt_of_le_of_lt hk_div_le hk_3_40)⟩
    · exfalso
      have hd_gt :
          (baseSize M₀ r s_half : ℝ) /
            (((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) < d := lt_of_not_ge hd_small
      have hd_le_exp :
          d ≤ Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) *
            (baseSize M₀ r s_half : ℝ) /
            (2 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) := by
        have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
        have hd_half : d ≤ (1 / 2 : ℝ) * (w : ℝ) * (baseSize M₀ r s_half : ℝ) := by
          have hwN_pos : 0 < (w : ℝ) * (baseSize M₀ r s_half : ℝ) := mul_pos hw_pos hN₀_pos
          linarith
        have hm := mul_le_mul_of_nonneg_right hw_exp
          (by positivity : 0 ≤ (1 / 2 : ℝ) * (baseSize M₀ r s_half : ℝ))
        have hid :
            Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) /
              (((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) *
              ((1 / 2 : ℝ) * (baseSize M₀ r s_half : ℝ)) =
            Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) *
              (baseSize M₀ r s_half : ℝ) /
              (2 * ((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)) := by ring
        linarith
      obtain ⟨j₀, hj₀_mem, hfar⟩ :=
        exists_index_far_from_multiples hM₀ hr hs_lcm hd_gt hd_le_exp
      obtain ⟨p₀, hp₀_lo, hp₀_hi, hj₀_eq⟩ := exists_mid_index_jOf_eq hj₀_mem hspan_I
      have hp₀_lt : p₀ < w * s_half := by omega
      have hp₀_I := mem_active_of_between hs1 hx_map hmono hstep
        (fun q ↦ (hyLin_bounds q).2) hp_max_lt hmin_ne hmax_ne hp₀_lo hp₀_hi
      have hp₀_ne : (X ∩ yLin M₀ r s_half t p₀).Nonempty := (Finset.mem_filter.mp hp₀_I).2
      obtain ⟨hmid, h_idx, hslice⟩ := middle_interval_slice_and_bound hs1 hε_qtr hd
        hx_map hmono hdist hmin_ne hmax_ne hp₀_ne hp₀_lo hp₀_hi
      set ℓ := (X ∩ yLin M₀ r s_half t p₀).card
      have hℓ_upper :
          (ℓ : ℝ) ≤ 12 * ((2 * s_half : ℕ) : ℝ) * (r : ℝ) * (Nat.factorial r : ℝ) :=
        card_inter_yLin_le_of_far hr hM₀ hs_seven hε₀ hd hd_qtr hw_eps hdist hX_col
          hp₀_lt hj₀_mem hj₀_eq hfar hslice
      have hcard_lo := (hyLin_bounds p₀).1
      have hℓ_ws_gt :
          (3 / 10 : ℝ) * (k : ℝ) < (ℓ : ℝ) * ((w : ℝ) * ((2 * s_half : ℕ) : ℝ)) := by
        have h1 : (5 / 2 : ℝ) * (ℓ : ℝ) * d ≤
            ((5 / 8 : ℝ) * (ℓ : ℝ) * (w : ℝ)) * (baseSize M₀ r s_half : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hd_qtr
            (by positivity : (0 : ℝ) ≤ (5 / 2 : ℝ) * (ℓ : ℝ))
          linarith
        have hprod_lt :
            ((3 / 16 : ℝ) * ((k : ℝ) / ((2 * s_half : ℕ) : ℝ))) * (baseSize M₀ r s_half : ℝ) <
              ((5 / 8 : ℝ) * (ℓ : ℝ) * (w : ℝ)) * (baseSize M₀ r s_half : ℝ) := by
          linarith
        have h2 := lt_of_mul_lt_mul_right hprod_lt hN₀_pos.le
        have h3 := mul_lt_mul_of_pos_right h2 hs_pos
        have hid1 :
            (3 / 16 : ℝ) * ((k : ℝ) / ((2 * s_half : ℕ) : ℝ)) * ((2 * s_half : ℕ) : ℝ) =
              (3 / 16 : ℝ) * (k : ℝ) := by
          rw [mul_assoc, div_mul_cancel₀ _ hs_pos.ne']
        linarith
      have hℓ_lower : (3 / 2 : ℝ) * ε * (Nat.factorial (r - 1) : ℝ) * (k : ℝ) < (ℓ : ℝ) := by
        have hfact_pos : (0 : ℝ) < (Nat.factorial (r - 1) : ℝ) := by
          exact_mod_cast Nat.factorial_pos (r - 1)
        have h5eps_pos : 0 < 5 * ε * (Nat.factorial (r - 1) : ℝ) := by positivity
        have hm := mul_lt_mul_of_pos_left hℓ_ws_gt h5eps_pos
        have hm_rhs :
            5 * ε * (Nat.factorial (r - 1) : ℝ) *
                ((ℓ : ℝ) * ((w : ℝ) * ((2 * s_half : ℕ) : ℝ))) =
              (ℓ : ℝ) * (5 * ε * (Nat.factorial (r - 1) : ℝ) *
                ((w : ℝ) * ((2 * s_half : ℕ) : ℝ))) := by ring
        have hle := mul_le_mul_of_nonneg_left hw_eps (by positivity : (0 : ℝ) ≤ (ℓ : ℝ))
        linarith
      linarith

end LargeProportion

section InductiveStep

/-- Inductive coloring step: if `φ₀` has no monochromatic `AP_{k₀}(ε)` on `[1, N₀]`, then
`inductiveColoring` has no monochromatic `AP_k(ε)` on `[1, N₁]`. -/
theorem not_hasMonoApproxArithProg_inductiveColoring {ε : ℝ} {k k₀ M₀ r s_half w t : ℕ}
    (hr : 2 ≤ r) (hM₀ : 1 ≤ M₀) (hs_lcm : lcmThreshold ≤ s_half) (hs_seven : 7 ≤ s_half)
    (hw : 1 ≤ w) (ht : 1 ≤ t) (hk : 16 * s_half ≤ k)
    (hε₀ : 0 < ε) (hε_top : ε < 1 / (2 * (r : ℝ))) (hεk : 1 ≤ ε * (k : ℝ))
    (ht_upper : 4 * r * s_half * t ≤ k)
    (ht_lower : (3 / 8 : ℝ) * (k : ℝ) / ((2 * s_half : ℕ) : ℝ) ≤ (r : ℝ) * (t : ℝ))
    (hw_exp : (w : ℝ) ≤ Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) /
      (((2 * s_half : ℕ) : ℝ) * (Nat.factorial (r - 1) : ℝ)))
    (hexp_eps : Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) ≤ 1 / (5 * ε))
    (hk_special : 12 * ((2 * s_half : ℕ) : ℝ) * (r : ℝ) * (Nat.factorial r : ℝ) <
      (3 / 2 : ℝ) * ε * (Nat.factorial (r - 1) : ℝ) * (k : ℝ))
    (hk₀_upper : (k₀ : ℝ) ≤ (k : ℝ) / ((r : ℝ) * ((2 * s_half : ℕ) : ℝ)))
    {φ₀ : ℕ → Fin (r - 1)}
    (hφ₀ : ¬ HasMonoApproxArithProg ε k₀ (r - 1) (Finset.Icc 1 (baseSize M₀ r s_half)) φ₀) :
    ¬ HasMonoApproxArithProg ε k r (Finset.Icc 1 (totalGridSize M₀ r s_half w t))
      (inductiveColoring M₀ r s_half t hr φ₀) := by
  classical
  intro hmono
  obtain ⟨c, X, hX_sub, hX_ap, hX_col⟩ := hasMonoApproxArithProg_iff.mp hmono
  obtain ⟨i₁, hi₁_mem, j₁, hj₁_mem, hℓ_ge⟩ :=
    exists_intervalYij_inter_card_ge hr hM₀ hs_lcm hs_seven hw ht hk hε₀ hε_top hεk
      ht_upper ht_lower hw_exp hexp_eps hk_special hX_sub hX_ap hX_col
  obtain ⟨hi₁_1, _⟩ := Finset.mem_Icc.mp hi₁_mem
  obtain ⟨hj₁_1, hj₁_s⟩ := Finset.mem_Icc.mp hj₁_mem
  set Y₁ := X ∩ intervalYij M₀ r s_half t i₁ j₁
  set ℓ := Y₁.card
  set D₁ := blockLen M₀ r s_half j₁
  set β₁ := betaOffset M₀ r s_half t i₁ j₁
  have hs_pos : (0 : ℝ) < ((2 * s_half : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * s_half by omega)
  have hk_le_2sℓ : k ≤ 2 * s_half * ℓ := by
    have hR : (k : ℝ) ≤ ((2 * s_half : ℕ) : ℝ) * (ℓ : ℝ) := by
      have hm := (div_le_iff₀ hs_pos).mp hℓ_ge
      linarith
    exact_mod_cast hR
  have hℓ_thresh : t * (r + 1) + 2 ≤ ℓ := by
    have h4 : 4 * (2 * s_half) * (t * (r + 1) + 2) ≤ 4 * (2 * s_half * ℓ) := by
      have hr_lin : 2 * (r + 1) ≤ 3 * r := by omega
      have hterm1 : 8 * s_half * t * (r + 1) ≤ 3 * k := by
        calc
          8 * s_half * t * (r + 1) = 4 * s_half * t * (2 * (r + 1)) := by ring
          _ ≤ 4 * s_half * t * (3 * r) := Nat.mul_le_mul_left _ hr_lin
          _ = 3 * (4 * r * s_half * t) := by ring
          _ ≤ 3 * k := Nat.mul_le_mul_left 3 ht_upper
      calc
        4 * (2 * s_half) * (t * (r + 1) + 2) = 8 * s_half * t * (r + 1) + 16 * s_half := by ring
        _ ≤ 3 * k + k := Nat.add_le_add hterm1 hk
        _ = 4 * k := by ring
        _ ≤ 4 * (2 * s_half * ℓ) := Nat.mul_le_mul_left 4 hk_le_2sℓ
    have hmul_eq : 4 * (2 * s_half * ℓ) = 4 * (2 * s_half) * ℓ := by ring
    rw [hmul_eq] at h4
    exact Nat.le_of_mul_le_mul_left h4 (by omega)
  have hε_half : ε ≤ 1 / 2 := by
    have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    exact le_trans hε_top.le (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hY₁_ap : IsApproxArithProg ε ℓ Y₁ := by
    dsimp only [Y₁, ℓ]
    rw [intervalYij_def]
    exact hX_ap.inter_Icc_of_le_half hε_half _ _
  have hβ₁_le : ∀ z ∈ Y₁, β₁ ≤ z := fun z hz ↦ by
    have hmem := Finset.mem_Icc.mp
      (intervalYij_def M₀ r s_half t i₁ j₁ ▸ (Finset.mem_inter.mp hz).2)
    dsimp only [β₁] at *; omega
  let X' : Finset ℕ := Y₁.image (· - β₁)
  have hX'_ap : IsApproxArithProg ε ℓ X' := hY₁_ap.image_sub_right hβ₁_le
  have hX'_sub : X' ⊆ Finset.Icc 1 (r * t * D₁) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hmem := Finset.mem_Icc.mp
      (intervalYij_def M₀ r s_half t i₁ j₁ ▸ (Finset.mem_inter.mp hz).2)
    rw [Finset.mem_Icc]
    dsimp only [β₁, D₁] at *
    exact ⟨by omega, by omega⟩
  obtain ⟨χ', hχ'_alt, hχ'_one⟩ :=
    exists_alternateLabelingNat_on_intervalYij (t := t) hM₀ hr hi₁_1 hj₁_1 hj₁_s φ₀ c
  have hX'_mono : ∀ y ∈ X', χ' y = 1 := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hz_X, hz_Y⟩ := Finset.mem_inter.mp hz
    exact hχ'_one z hz_Y (hX_col z hz_X)
  obtain ⟨idx, hidx_lt, hblk_card⟩ :=
    exists_dBlock_inter_card_ge (blockLen_pos hM₀) hr ht hℓ_thresh hε₀ hε_top
      hχ'_alt hX'_sub hX'_ap hX'_mono
  let u : ℕ := idx / r + 1
  let v : Fin r := ⟨idx % r, Nat.mod_lt idx (by omega)⟩
  have hu1 : 1 ≤ u := Nat.le_add_left 1 _
  have hut : u ≤ t := by
    have hdiv : idx / r < t := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith [mul_comm r t])
    dsimp only [u]; omega
  have hidx_decomp : (u - 1) * r + v.1 = idx := by
    dsimp only [u, v]
    rw [Nat.add_sub_cancel, mul_comm, Nat.div_add_mod]
  set Z := X ∩ intervalZuv M₀ r s_half t i₁ j₁ u v.1
  have hZ_sub_Y₁ : Z ⊆ Y₁ := by
    intro z hz
    obtain ⟨hz_X, hz_Z⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_inter.mpr ⟨hz_X, intervalZuv_subset_intervalYij hu1 hut v hz_Z⟩
  have hZ_img : Z.image (· - β₁) = X' ∩ dBlock D₁ idx := by
    ext y
    simp only [Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz_Y₁ := hZ_sub_Y₁ hz
      refine ⟨Finset.mem_image_of_mem _ hz_Y₁, ?_⟩
      have hz_Z := (Finset.mem_inter.mp hz).2
      rw [intervalZuv_eq_dBlock_shift, hidx_decomp] at hz_Z
      obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hz_Z
      dsimp only [β₁, D₁] at *
      rwa [Nat.add_sub_cancel]
    · rintro ⟨hy_X', hy_blk⟩
      obtain ⟨z, hz_Y₁, rfl⟩ := Finset.mem_image.mp hy_X'
      have hle := hβ₁_le z hz_Y₁
      refine ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz_Y₁).1, ?_⟩, rfl⟩
      rw [intervalZuv_eq_dBlock_shift, hidx_decomp]
      exact Finset.mem_image.mpr ⟨z - β₁, hy_blk, Nat.sub_add_cancel hle⟩
  have hcard_Z_eq : (X' ∩ dBlock D₁ idx).card = Z.card := by
    rw [← hZ_img]
    exact Finset.card_image_of_injOn fun z₁ hz₁ z₂ hz₂ heq ↦ by
      have h1 := hβ₁_le z₁ (hZ_sub_Y₁ hz₁)
      have h2 := hβ₁_le z₂ (hZ_sub_Y₁ hz₂)
      omega
  have hk₀_le_Z : k₀ ≤ Z.card := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hr_sub_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have h1 : (k : ℝ) / ((r : ℝ) * ((2 * s_half : ℕ) : ℝ)) ≤ (ℓ : ℝ) / (r : ℝ) := by
      rw [show (k : ℝ) / ((r : ℝ) * ((2 * s_half : ℕ) : ℝ)) =
        ((k : ℝ) / ((2 * s_half : ℕ) : ℝ)) / (r : ℝ) by ring]
      exact div_le_div_of_nonneg_right hℓ_ge hr_pos.le
    have h2 : (ℓ : ℝ) / (r : ℝ) ≤ (ℓ : ℝ) / ((r : ℝ) - 1) :=
      div_le_div_of_nonneg_left (by positivity) hr_sub_pos (by linarith)
    have hR : (k₀ : ℝ) ≤ (Z.card : ℝ) := by
      rw [hcard_Z_eq] at hblk_card
      linarith
    exact_mod_cast hR
  have hZ_ap : IsApproxArithProg ε Z.card Z := by
    dsimp only [Z]
    rw [intervalZuv_def]
    exact hX_ap.inter_Icc_of_le_half hε_half _ _
  obtain ⟨Z₀, hZ₀_sub, hZ₀_ap⟩ := hasApproxArithProg_iff.mp
    ((hasApproxArithProg_iff.mpr ⟨Z, Finset.Subset.rfl, hZ_ap⟩).mono_length hk₀_le_Z)
  refine not_hasMonoApproxArithProg_intervalZuv (v := v) hr hi₁_1 hj₁_1 hj₁_s hu1 hut hφ₀ ?_
  rw [hasMonoApproxArithProg_iff]
  refine ⟨c, Z₀, fun z hz ↦ (Finset.mem_inter.mp (hZ₀_sub hz)).2, hZ₀_ap, fun z hz ↦ ?_⟩
  exact hX_col z (Finset.mem_inter.mp (hZ₀_sub hz)).1

end InductiveStep

end Papers.arxiv_2102_04651
