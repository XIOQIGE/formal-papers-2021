module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Li, Anatoly Alikhanov, Yalchin
   Efendiev, Wing Tat Leung, "Partially Explicit Time Discretization for Nonlinear Time
   Fractional Diffusion Equations", arXiv:2110.13248, https://arxiv.org/abs/2110.13248, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106440. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth `C²` Quintic Hermite Cutoff Function

This module constructs the explicit `C²` scalar quintic Hermite cutoff `cutoffQuintic a b`
transitioning from `1` on `(-∞, a]` to `0` on `[b, ∞)` for `a < b`, together with uniform first-
and second-derivative bounds used to regularize the Section 4.3 nonlinear diffusion energy
(`arXiv:2110.13248v1`).

## Main declarations

- `cutoffQuintic`: explicit `C²` scalar quintic Hermite cutoff equal to `1` on `(-∞, a]` and `0` on
  `[b, ∞)` for `a < b`.
- `contDiff_cutoffQuintic`, `abs_deriv_cutoffQuintic_le`,
  `abs_iteratedDeriv_two_cutoffQuintic_le`: `C²` regularity and uniform first/second derivative
  bounds `2 / (b - a)` and `60 / (b - a)²`.

## Source correspondence

- Supports the Section 4.3 nonlinear diffusion potential regularization
  (`paper1.tex`, lines 541, 978–982).

-/

public section

noncomputable section

namespace Papers.arxiv_2110_13248

open Filter Set
open scoped ContDiff Topology

section QuinticCutoff

private def unitCutoffPoly (s : ℝ) : ℝ :=
  1 - 10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5

private def unitCutoffPoly' (s : ℝ) : ℝ :=
  -30 * s ^ 2 * (1 - s) ^ 2

private def unitCutoffPoly'' (s : ℝ) : ℝ :=
  -60 * s * (1 - s) * (1 - 2 * s)

private lemma hasDerivAt_unitCutoffPoly (s : ℝ) :
    HasDerivAt unitCutoffPoly (unitCutoffPoly' s) s := by
  have h0 : unitCutoffPoly = fun t : ℝ ↦ 1 - 10 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5 := rfl
  rw [h0]
  have hd := (((((hasDerivAt_pow 3 s).const_mul 10).const_sub (1 : ℝ)).add
    ((hasDerivAt_pow 4 s).const_mul 15)).sub ((hasDerivAt_pow 5 s).const_mul 6))
  refine hd.congr_deriv ?_
  rw [unitCutoffPoly']
  ring

private lemma hasDerivAt_unitCutoffPoly' (s : ℝ) :
    HasDerivAt unitCutoffPoly' (unitCutoffPoly'' s) s := by
  have h0 : unitCutoffPoly' = fun t : ℝ ↦ -30 * t ^ 2 + 60 * t ^ 3 - 30 * t ^ 4 := by
    ext t; rw [unitCutoffPoly']; ring
  rw [h0]
  have hd := ((((hasDerivAt_pow 2 s).const_mul (-30 : ℝ)).add
    ((hasDerivAt_pow 3 s).const_mul 60)).sub ((hasDerivAt_pow 4 s).const_mul 30))
  refine hd.congr_deriv ?_
  rw [unitCutoffPoly'']
  ring

private lemma unitCutoffPoly_mem_Icc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    unitCutoffPoly s ∈ Icc (0 : ℝ) 1 := by
  have hlow : 0 ≤ unitCutoffPoly s := by
    rw [show unitCutoffPoly s = (1 - s) ^ 3 * (1 + 3 * s + 6 * s ^ 2) by
      rw [unitCutoffPoly]; ring]
    have h1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have h2 : 0 ≤ 1 + 3 * s + 6 * s ^ 2 := by nlinarith [hs.1, sq_nonneg s]
    exact mul_nonneg (pow_nonneg h1 3) h2
  have hhigh : unitCutoffPoly s ≤ 1 := by
    have hsub : 0 ≤ 1 - unitCutoffPoly s := by
      rw [show 1 - unitCutoffPoly s = s ^ 3 * (6 * (s - 1) ^ 2 + (4 - 3 * s)) by
        rw [unitCutoffPoly]; ring]
      have h2 : 0 ≤ 6 * (s - 1) ^ 2 + (4 - 3 * s) := by nlinarith [hs.2, sq_nonneg (s - 1)]
      exact mul_nonneg (pow_nonneg hs.1 3) h2
    linarith
  exact ⟨hlow, hhigh⟩

private lemma abs_unitCutoffPoly'_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |unitCutoffPoly' s| ≤ 2 := by
  have hfac : unitCutoffPoly' s = -30 * (s * (1 - s)) ^ 2 := by rw [unitCutoffPoly']; ring
  have h0 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  have hq : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (1 - 2 * s)]
  have hsq : (s * (1 - s)) ^ 2 ≤ 1 / 16 := by nlinarith
  rw [hfac, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 30),
    abs_of_nonneg (sq_nonneg _)]
  linarith

private lemma abs_unitCutoffPoly''_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |unitCutoffPoly'' s| ≤ 60 := by
  have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  have h1s : |1 - s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h2s : |1 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [unitCutoffPoly'', abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 60)]
  have hm : |s| * |1 - s| * |1 - 2 * s| ≤ 1 := by
    calc |s| * |1 - s| * |1 - 2 * s| ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  linarith

private def unitCutoffQuintic (s : ℝ) : ℝ :=
  if s ≤ 0 then 1 else if 1 ≤ s then 0 else unitCutoffPoly s

private def unitCutoffQuintic' (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 0 else unitCutoffPoly' s

private def unitCutoffQuintic'' (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if 1 ≤ s then 0 else unitCutoffPoly'' s

private lemma hasDerivAt_paste_point {f f' g g' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ x, a ≤ x → HasDerivWithinAt f (f' x) (Ici a) x)
    (hg : ∀ x, x < a → HasDerivAt g (g' x) x)
    (hg_deriv : HasDerivWithinAt g (g' a) (Iic a) a)
    (ha_val : g a = f a) (ha_deriv : g' a = f' a) (x : ℝ) :
    HasDerivAt (fun t ↦ if a ≤ t then f t else g t) (if a ≤ x then f' x else g' x) x := by
  set F : ℝ → ℝ := fun t ↦ if a ≤ t then f t else g t
  have hR : EqOn F f (Ici a) := fun t ht ↦ by
    dsimp [F]; split_ifs with h
    · rfl
    · exact (h ht).elim
  have hL : EqOn F g (Iic a) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [F, ha_val]
    · dsimp [F]; split_ifs with h
      · exact (hlt.not_ge h).elim
      · rfl
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · split_ifs with h
    · exact (hlt.not_ge h).elim
    · exact (hg x hlt).congr_of_eventuallyEq (eventuallyEq_of_mem (Iic_mem_nhds hlt) hL)
  · split_ifs with h
    · have hleft : HasDerivWithinAt F (f' x) (Iic x) x := by
        rw [← ha_deriv]; exact hg_deriv.congr_of_mem hL self_mem_Iic
      have hright : HasDerivWithinAt F (f' x) (Ici x) x :=
        (hf x le_rfl).congr_of_mem hR self_mem_Ici
      have hu := hleft.union hright
      rw [Iic_union_Ici] at hu
      exact hu.hasDerivAt univ_mem
    · exact (h le_rfl).elim
  · split_ifs with h
    · exact ((hf x hgt.le).congr_of_mem hR hgt.le).hasDerivAt (Ici_mem_nhds hgt)
    · exact (h hgt.le).elim

private lemma hasDerivAt_paste_unit {f f' : ℝ → ℝ} (cL cR : ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (h0_val : cL = f 0) (h0_der : 0 = f' 0)
    (h1_val : f 1 = cR) (h1_der : f' 1 = 0) (s : ℝ) :
    HasDerivAt (fun t ↦ if t ≤ 0 then cL else if 1 ≤ t then cR else f t)
      (if s ≤ 0 then 0 else if 1 ≤ s then 0 else f' s) s := by
  have h_eq : (fun t ↦ if t ≤ 0 then cL else if 1 ≤ t then cR else f t) =
      fun t ↦ if 1 ≤ t then cR else if 0 ≤ t then f t else cL := by
    ext t
    by_cases ht0 : t ≤ 0 <;> by_cases ht1 : 1 ≤ t
    · linarith
    · rcases eq_or_lt_of_le ht0 with rfl | hlt
      · simp [h0_val]
      · simp [ht0, ht1, hlt.not_ge]
    · simp [ht0, ht1]
    · simp [ht0, ht1, (not_le.mp ht0).le]
  have hd_eq : (fun t ↦ if t ≤ 0 then (0 : ℝ) else if 1 ≤ t then 0 else f' t) =
      fun t ↦ if 1 ≤ t then 0 else if 0 ≤ t then f' t else 0 := by
    ext t
    by_cases ht0 : t ≤ 0 <;> by_cases ht1 : 1 ≤ t
    · linarith
    · rcases eq_or_lt_of_le ht0 with rfl | hlt
      · rw [← h0_der]; simp
      · simp [ht0, ht1, hlt.not_ge]
    · simp [ht0, ht1]
    · simp [ht0, ht1, (not_le.mp ht0).le]
  rw [h_eq, congrFun hd_eq s]
  have h_mid : ∀ x, HasDerivAt (fun t ↦ if 0 ≤ t then f t else cL)
      (if 0 ≤ x then f' x else 0) x :=
    hasDerivAt_paste_point (fun x _ ↦ (hf x).hasDerivWithinAt)
      (fun x _ ↦ hasDerivAt_const x cL) (hasDerivAt_const 0 cL).hasDerivWithinAt h0_val h0_der
  have hev : (fun t ↦ if 0 ≤ t then f t else cL) =ᶠ[𝓝 (1 : ℝ)] f := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    simp [ht.le]
  refine hasDerivAt_paste_point (fun x _ ↦ (hasDerivAt_const x cR).hasDerivWithinAt)
    (fun x _ ↦ h_mid x) ?_ (by simp [h1_val]) (by simp [h1_der]) s
  simpa using ((hf 1).congr_of_eventuallyEq hev).hasDerivWithinAt

private lemma hasDerivAt_unitCutoffQuintic (s : ℝ) :
    HasDerivAt unitCutoffQuintic (unitCutoffQuintic' s) s :=
  hasDerivAt_paste_unit 1 0 hasDerivAt_unitCutoffPoly
    (by norm_num [unitCutoffPoly]) (by norm_num [unitCutoffPoly'])
    (by norm_num [unitCutoffPoly]) (by norm_num [unitCutoffPoly']) s

private lemma hasDerivAt_unitCutoffQuintic' (s : ℝ) :
    HasDerivAt unitCutoffQuintic' (unitCutoffQuintic'' s) s :=
  hasDerivAt_paste_unit 0 0 hasDerivAt_unitCutoffPoly'
    (by norm_num [unitCutoffPoly']) (by norm_num [unitCutoffPoly''])
    (by norm_num [unitCutoffPoly']) (by norm_num [unitCutoffPoly'']) s

private lemma clamp_mem_Icc (s : ℝ) : min (max s 0) 1 ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (le_max_right s 0) zero_le_one, min_le_right _ _⟩

private lemma unitCutoffQuintic''_eq_clamp (s : ℝ) :
    unitCutoffQuintic'' s = unitCutoffPoly'' (min (max s 0) 1) := by
  rw [unitCutoffQuintic'']
  split_ifs with hs0 hs1
  · rw [max_eq_right hs0, min_eq_left zero_le_one]; norm_num [unitCutoffPoly'']
  · rw [max_eq_left (by linarith), min_eq_right hs1]; norm_num [unitCutoffPoly'']
  · rw [max_eq_left (by linarith), min_eq_left (by linarith)]

private lemma unitCutoffQuintic'_eq_clamp (s : ℝ) :
    unitCutoffQuintic' s = unitCutoffPoly' (min (max s 0) 1) := by
  rw [unitCutoffQuintic']
  split_ifs with hs0 hs1
  · rw [max_eq_right hs0, min_eq_left zero_le_one]; norm_num [unitCutoffPoly']
  · rw [max_eq_left (by linarith), min_eq_right hs1]; norm_num [unitCutoffPoly']
  · rw [max_eq_left (by linarith), min_eq_left (by linarith)]

private lemma contDiff_unitCutoffQuintic : ContDiff ℝ 2 unitCutoffQuintic := by
  have hcont2 : Continuous unitCutoffQuintic'' := by
    have heq : unitCutoffQuintic'' = fun s ↦ unitCutoffPoly'' (min (max s 0) 1) :=
      funext unitCutoffQuintic''_eq_clamp
    rw [heq]
    unfold unitCutoffPoly''
    fun_prop
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_unitCutoffQuintic x).differentiableAt, by simp, ?_⟩
  rw [show deriv unitCutoffQuintic = unitCutoffQuintic' from
    funext fun x ↦ (hasDerivAt_unitCutoffQuintic x).deriv]
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_unitCutoffQuintic' x).differentiableAt, ?_⟩
  rw [show deriv unitCutoffQuintic' = unitCutoffQuintic'' from
    funext fun x ↦ (hasDerivAt_unitCutoffQuintic' x).deriv]
  exact hcont2

/-- Explicit `C²` scalar quintic Hermite cutoff equal to `1` for `t ≤ a` and `0` for `b ≤ t`
when `a < b`, transitioning smoothly via `1 - 10 s³ + 15 s⁴ - 6 s⁵` with `s = (t - a) / (b - a)`.
-/
def cutoffQuintic (a b t : ℝ) : ℝ :=
  if t ≤ a then 1
  else if b ≤ t then 0
  else
    let s := (t - a) / (b - a)
    1 - 10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5

/-- Defining formula for `cutoffQuintic`. -/
theorem cutoffQuintic_def (a b t : ℝ) :
    cutoffQuintic a b t =
      if t ≤ a then 1
      else if b ≤ t then 0
      else
        let s := (t - a) / (b - a)
        1 - 10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5 := by
  unfold cutoffQuintic
  rfl

@[simp, grind =]
theorem cutoffQuintic_of_le_left {a b t : ℝ} (ht : t ≤ a) :
    cutoffQuintic a b t = 1 := by
  rw [cutoffQuintic_def]
  split_ifs
  rfl

@[simp, grind =]
theorem cutoffQuintic_of_le_right {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    cutoffQuintic a b t = 0 := by
  rw [cutoffQuintic_def]
  split_ifs with hta
  · linarith
  · rfl

/-- `cutoffQuintic a b t` takes values in `[0, 1]` for all `a, b, t : ℝ`. -/
theorem cutoffQuintic_mem_Icc (a b t : ℝ) : cutoffQuintic a b t ∈ Icc (0 : ℝ) 1 := by
  rw [cutoffQuintic_def]
  split_ifs with hta hbt
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · have hat : a < t := lt_of_not_ge hta
    have htb : t < b := lt_of_not_ge hbt
    have hba : 0 < b - a := by linarith
    refine unitCutoffPoly_mem_Icc ⟨div_nonneg (by linarith) hba.le, ?_⟩
    rw [div_le_one hba]
    linarith

private lemma cutoffQuintic_eq_comp {a b : ℝ} (hab : a < b) :
    cutoffQuintic a b = fun t ↦ unitCutoffQuintic ((t - a) / (b - a)) := by
  ext t
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [cutoffQuintic_def, unitCutoffQuintic]
  by_cases hta : t ≤ a
  · have hdiv : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
    simp [hta, hdiv]
  · have hdiv0 : ¬ (t - a) / (b - a) ≤ 0 := by
      rw [not_le]
      exact div_pos (by linarith) hba
    by_cases hbt : b ≤ t
    · have hdiv1 : 1 ≤ (t - a) / (b - a) := (one_le_div hba).mpr (by linarith)
      simp [hta, hbt, hdiv0, hdiv1]
    · have hdiv1 : ¬ 1 ≤ (t - a) / (b - a) := by
        rw [not_le, div_lt_one hba]
        linarith
      simp [hta, hbt, hdiv0, hdiv1, unitCutoffPoly]

/-- Whenever `a < b`, `cutoffQuintic a b` is of class `C²` on `ℝ`. -/
theorem contDiff_cutoffQuintic {a b : ℝ} (hab : a < b) : ContDiff ℝ 2 (cutoffQuintic a b) := by
  rw [cutoffQuintic_eq_comp hab]
  have haff : ContDiff ℝ 2 (fun t : ℝ ↦ (t - a) / (b - a)) := by fun_prop
  exact contDiff_unitCutoffQuintic.comp haff

private lemma hasDerivAt_cutoffQuintic {a b : ℝ} (hab : a < b) (t : ℝ) :
    HasDerivAt (cutoffQuintic a b)
      (unitCutoffQuintic' ((t - a) / (b - a)) / (b - a)) t := by
  rw [cutoffQuintic_eq_comp hab]
  have haff : HasDerivAt (fun x : ℝ ↦ (x - a) / (b - a)) (1 / (b - a)) t := by
    simpa using ((hasDerivAt_id t).sub_const a).div_const (b - a)
  simpa [Function.comp_def, div_eq_mul_inv] using
    (hasDerivAt_unitCutoffQuintic ((t - a) / (b - a))).comp t haff

private lemma hasDerivAt_deriv_cutoffQuintic {a b : ℝ} (hab : a < b) (t : ℝ) :
    HasDerivAt (deriv (cutoffQuintic a b))
      (unitCutoffQuintic'' ((t - a) / (b - a)) / (b - a) ^ 2) t := by
  have hf_eq : deriv (cutoffQuintic a b) =
      fun x ↦ unitCutoffQuintic' ((x - a) / (b - a)) / (b - a) :=
    funext fun x ↦ (hasDerivAt_cutoffQuintic hab x).deriv
  rw [hf_eq]
  have haff : HasDerivAt (fun x : ℝ ↦ (x - a) / (b - a)) (1 / (b - a)) t := by
    simpa using ((hasDerivAt_id t).sub_const a).div_const (b - a)
  have hc := ((hasDerivAt_unitCutoffQuintic' ((t - a) / (b - a))).comp t haff).div_const (b - a)
  refine hc.congr_deriv ?_
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  field_simp

/-- The first derivative of `cutoffQuintic a b` vanishes on `(-∞, a]` when `a < b`. -/
theorem deriv_cutoffQuintic_of_le_left {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    deriv (cutoffQuintic a b) t = 0 := by
  rw [(hasDerivAt_cutoffQuintic hab t).deriv]
  have hdiv : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [unitCutoffQuintic', hdiv]

/-- The first derivative of `cutoffQuintic a b` vanishes on `[b, ∞)` when `a < b`. -/
theorem deriv_cutoffQuintic_of_le_right {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    deriv (cutoffQuintic a b) t = 0 := by
  rw [(hasDerivAt_cutoffQuintic hab t).deriv]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiv : 1 ≤ (t - a) / (b - a) := (one_le_div hba).mpr (by linarith)
  simp [unitCutoffQuintic', hdiv]

/-- The second derivative of `cutoffQuintic a b` vanishes on `(-∞, a]` when `a < b`. -/
theorem iteratedDeriv_two_cutoffQuintic_of_le_left {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    iteratedDeriv 2 (cutoffQuintic a b) t = 0 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    (hasDerivAt_deriv_cutoffQuintic hab t).deriv]
  have hdiv : (t - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [unitCutoffQuintic'', hdiv]

/-- The second derivative of `cutoffQuintic a b` vanishes on `[b, ∞)` when `a < b`. -/
theorem iteratedDeriv_two_cutoffQuintic_of_le_right {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    iteratedDeriv 2 (cutoffQuintic a b) t = 0 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    (hasDerivAt_deriv_cutoffQuintic hab t).deriv]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdiv : 1 ≤ (t - a) / (b - a) := (one_le_div hba).mpr (by linarith)
  simp [unitCutoffQuintic'', hdiv]

/-- Uniform first-derivative bound `|(cutoffQuintic a b)' t| ≤ 2 / (b - a)` for `a < b`. -/
theorem abs_deriv_cutoffQuintic_le {a b t : ℝ} (hab : a < b) :
    |deriv (cutoffQuintic a b) t| ≤ 2 / (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [(hasDerivAt_cutoffQuintic hab t).deriv, abs_div, abs_of_pos hba,
    unitCutoffQuintic'_eq_clamp]
  exact div_le_div_of_nonneg_right (abs_unitCutoffPoly'_le (clamp_mem_Icc _)) hba.le

/-- Uniform second-derivative bound `|(cutoffQuintic a b)'' t| ≤ 60 / (b - a)²` for `a < b`. -/
theorem abs_iteratedDeriv_two_cutoffQuintic_le {a b t : ℝ} (hab : a < b) :
    |iteratedDeriv 2 (cutoffQuintic a b) t| ≤ 60 / (b - a) ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    (hasDerivAt_deriv_cutoffQuintic hab t).deriv, abs_div, abs_of_pos (sq_pos_of_pos hba),
    unitCutoffQuintic''_eq_clamp]
  exact div_le_div_of_nonneg_right (abs_unitCutoffPoly''_le (clamp_mem_Icc _)) (sq_nonneg _)

/-- Exact derivative relation
`(deriv (cutoffQuintic a b))' t = iteratedDeriv 2 (cutoffQuintic a b) t` for `a < b`. -/
theorem hasDerivAt_deriv_cutoffQuintic_iteratedDeriv {a b : ℝ} (hab : a < b) (t : ℝ) :
    HasDerivAt (deriv (cutoffQuintic a b)) (iteratedDeriv 2 (cutoffQuintic a b) t) t := by
  have hd := hasDerivAt_deriv_cutoffQuintic hab t
  have h2eq : iteratedDeriv 2 (cutoffQuintic a b) t = deriv (deriv (cutoffQuintic a b)) t := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2eq, hd.deriv]
  exact hd

end QuinticCutoff

end Papers.arxiv_2110_13248
