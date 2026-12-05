module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McGregor, David Tench, Hoa T. Vu,
   "Maximum Coverage in the Data Stream Model: Parameterized and Generalized", arXiv:2102.08476,
   https://arxiv.org/abs/2102.08476. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08476.AntiConcentration53
public import CslibFrontier.Computability.Communication.Information
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Single-Coordinate Bound for Two-Sided `GHD_d` (Section 5.3)

This module defines the two-sided `OR_m(GHD_d)` promise and hard distributions `ghdNoDist` /
`ghdYesDist`, proves the base-2 entropy event bound and finite telescoping layer-cake
decomposition, and establishes the single-coordinate factorized transcript bound
`factorized_transcript_bound` combining `anticoncentration_rectangle`, `bandSet_card_ge`, and
`Cslib.Communication.externalInfoCost_sub_internalInfoCost`.

## Main definitions

* `Papers.arxiv_2102_08476.TwoSidedGHD_NO`, `Papers.arxiv_2102_08476.TwoSidedGHD_YES`:
  promise NO and YES instances of `OR_m(GHD_d)`.
* `Papers.arxiv_2102_08476.ghdNoDist`, `Papers.arxiv_2102_08476.ghdYesDist`:
  uniform hard NO and YES distributions on `bandSet d` and `farSet d`.

## Main results

* `Papers.arxiv_2102_08476.factorized_transcript_bound`: single-coordinate rectangle-mixture
  bound linking NO-mass, YES-mass, and internal information cost.
-/

public section

namespace Papers.arxiv_2102_08476

open Finset Cslib.Communication Cslib.Probability
open scoped ENNReal

/-! ### Promise Definition for Two-Sided `OR_m(GHD_d)` -/

section PromiseDefs

/-- Promise NO instance of two-sided `OR_m(GHD_d)`: every coordinate `i : Fin m` lies in the
central band `|signDot (x i) (y i)| ≤ √d / 128`. -/
@[expose] def TwoSidedGHD_NO {m d : ℕ} (x y : Fin m → Fin d → Bool) : Prop :=
  ∀ i : Fin m, (x i, y i) ∈ bandSet d

/-- Promise YES instance of two-sided `OR_m(GHD_d)`: some coordinate `i : Fin m` lies in the far
region `|signDot (x i) (y i)| ≥ √d / 64`. -/
@[expose] def TwoSidedGHD_YES {m d : ℕ} (x y : Fin m → Fin d → Bool) : Prop :=
  ∃ i : Fin m, (x i, y i) ∈ farSet d

end PromiseDefs

/-! ### Hard Distributions, Base-2 Entropy Event Bound, and Finite Layer-Cake -/

section EntropyAndLayerCake

private theorem bandSet_nonempty {d : ℕ} (hd : 100000 ≤ d) : (bandSet d).Nonempty := by
  have h := bandSet_card_ge hd
  have hpos : (0 : ℝ) < ((bandSet d).card : ℝ) := lt_of_lt_of_le (by positivity) h
  exact Finset.card_pos.mp (by exact_mod_cast hpos)

private theorem farSet_nonempty {d : ℕ} (hd : 100000 ≤ d) : (farSet d).Nonempty := by
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have h := anticoncentration_rectangle hd (Finset.univ : Finset (Fin d → Bool)) Finset.univ
    (by
      have hc : ((Finset.univ : Finset (Fin d → Bool)).card : ℝ) / (2 : ℝ) ^ d = 1 := by
        simp [Fintype.card_fin]
      rw [hc]
      exact Real.exp_le_one_iff.mpr (by linarith))
    (by
      have hc : ((Finset.univ : Finset (Fin d → Bool)).card : ℝ) / (2 : ℝ) ^ d = 1 := by
        simp [Fintype.card_fin]
      rw [hc]
      exact Real.exp_le_one_iff.mpr (by linarith))
  have hpos : (0 : ℝ) < ((((Finset.univ : Finset (Fin d → Bool)) ×ˢ
      (Finset.univ : Finset (Fin d → Bool))).filter fun p : (Fin d → Bool) ×
      (Fin d → Bool) => (1 / 64 : ℝ) * Real.sqrt d ≤ |(signDot p.1 p.2 : ℝ)|).card : ℝ) := by
    have hcard : (0 : ℝ) < ((Finset.univ : Finset (Fin d → Bool)).card : ℝ) := by
      simp [Fintype.card_fin]
    exact lt_of_lt_of_le (by positivity) h
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by exact_mod_cast hpos)
  exact ⟨p, mem_farSet.mpr (by simpa only [Int.cast_abs] using (mem_filter.mp hp).2)⟩

/-- Hard NO distribution on `{0, 1}^d × {0, 1}^d`: uniform over `bandSet d`. -/
noncomputable def ghdNoDist {d : ℕ} (hd : 100000 ≤ d) :
    PMF ((Fin d → Bool) × (Fin d → Bool)) :=
  PMF.uniformOfFinset (bandSet d) (bandSet_nonempty hd)

/-- Hard YES distribution on `{0, 1}^d × {0, 1}^d`: uniform over `farSet d`. -/
noncomputable def ghdYesDist {d : ℕ} (hd : 100000 ≤ d) :
    PMF ((Fin d → Bool) × (Fin d → Bool)) :=
  PMF.uniformOfFinset (farSet d) (farSet_nonempty hd)

/-- Every pair in the support of `ghdNoDist` lies in `bandSet d`. -/
theorem mem_bandSet_of_ghdNoDist_ne_zero {d : ℕ} (hd : 100000 ≤ d)
    {p : (Fin d → Bool) × (Fin d → Bool)} (hp : ghdNoDist hd p ≠ 0) : p ∈ bandSet d := by
  by_contra hnot
  exact hp (by simp [ghdNoDist, PMF.uniformOfFinset_apply, hnot])

/-- Every pair in the support of `ghdYesDist` lies in `farSet d`. -/
theorem mem_farSet_of_ghdYesDist_ne_zero {d : ℕ} (hd : 100000 ≤ d)
    {p : (Fin d → Bool) × (Fin d → Bool)} (hp : ghdYesDist hd p ≠ 0) : p ∈ farSet d := by
  by_contra hnot
  exact hp (by simp [ghdYesDist, PMF.uniformOfFinset_apply, hnot])

private theorem entropy_uniformOfFinset {α : Type*} [Finite α]
    (S : Finset α) (hS : S.Nonempty) :
    PMF.entropy (PMF.uniformOfFinset S hS) = Real.logb 2 (S.card : ℝ) := by
  classical
  let := Fintype.ofFinite α
  rw [PMF.entropy_eq_sum]
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsum : ∑ a : α, Real.negMulLog ((PMF.uniformOfFinset S hS) a).toReal =
      Real.log (S.card : ℝ) := by
    have hpt (a : α) : Real.negMulLog ((PMF.uniformOfFinset S hS) a).toReal =
        if a ∈ S then Real.log (S.card : ℝ) / (S.card : ℝ) else 0 := by
      rw [PMF.uniformOfFinset_apply]
      by_cases ha : a ∈ S
      · simp only [ha, ite_true, ENNReal.toReal_inv, ENNReal.toReal_natCast, Real.negMulLog,
          Real.log_inv]
        ring
      · simp [ha]
    simp_rw [hpt, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
  rw [hsum, Real.logb]

private theorem two_mul_sub_entropy_ghdNoDist_le {d : ℕ} (hd : 100000 ≤ d) :
    2 * (d : ℝ) - PMF.entropy (ghdNoDist hd) ≤ 10 := by
  rw [ghdNoDist, entropy_uniformOfFinset]
  have hcard := bandSet_card_ge hd
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : Real.logb 2 ((1 / 1000 : ℝ) * (2 : ℝ) ^ (2 * d)) ≤
      Real.logb 2 ((bandSet d).card : ℝ) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) hcard
  have h2 : Real.logb 2 ((1 / 1000 : ℝ) * (2 : ℝ) ^ (2 * d)) =
      2 * (d : ℝ) - Real.logb 2 1000 := by
    rw [Real.logb_mul (by norm_num) (by positivity), one_div, Real.logb_inv,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    push_cast; ring
  have h3 : Real.logb 2 1000 ≤ 10 := by
    rw [Real.logb_le_iff_le_rpow one_lt_two (by norm_num)]
    norm_num
  linarith

private theorem mutualInfo_ghdNoDist_le {d : ℕ} (hd : 100000 ≤ d) :
    PMF.mutualInfo (ghdNoDist hd) ≤ 10 := by
  have h1 : PMF.mutualInfo (ghdNoDist hd) =
      PMF.entropy ((ghdNoDist hd).map Prod.fst) + PMF.entropy ((ghdNoDist hd).map Prod.snd) -
        PMF.entropy (ghdNoDist hd) := by
    have := PMF.mutualInfo_map (ghdNoDist hd) Prod.fst Prod.snd
    have hid : (fun p : (Fin d → Bool) × (Fin d → Bool) => (p.1, p.2)) = id :=
      funext fun ⟨_, _⟩ => rfl
    rw [hid, PMF.map_id] at this
    exact this
  have hfst : PMF.entropy ((ghdNoDist hd).map Prod.fst) ≤ (d : ℝ) := by
    refine (PMF.entropy_le_log_card _).trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hsnd : PMF.entropy ((ghdNoDist hd).map Prod.snd) ≤ (d : ℝ) := by
    refine (PMF.entropy_le_log_card _).trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  linarith [two_mul_sub_entropy_ghdNoDist_le hd]

/-- Base-2 entropy event bound: for any PMF `P` on a finite type `α` and any nonempty event
`E : Finset α`, `P(E) * log₂(|α| / |E|) ≤ (log₂|α| - H(P)) + 1`. -/
private theorem prob_mul_logb_inv_le {α : Type*} [Fintype α]
    (P : PMF α) (E : Finset α) (hE : E.Nonempty) :
    (∑ a ∈ E, (P a).toReal) * Real.logb 2 ((Fintype.card α : ℝ) / (E.card : ℝ)) ≤
      (Real.logb 2 (Fintype.card α : ℝ) - PMF.entropy P) + 1 := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card α : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hE.card_pos (Finset.card_le_univ E))
  have hEpos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- Helper: on any nonempty finset `S`, `∑_{a ∈ S} negMulLog (P a) ≤ pS * log |S| + negMulLog pS`
  have hsub_ent (S : Finset α) (hS : S.Nonempty) :
      ∑ a ∈ S, Real.negMulLog (P a).toReal ≤
        (∑ a ∈ S, (P a).toReal) * Real.log (S.card : ℝ) +
          Real.negMulLog (∑ a ∈ S, (P a).toReal) := by
    set pS := ∑ a ∈ S, (P a).toReal
    have hpS_nn : 0 ≤ pS := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    rcases eq_or_lt_of_le hpS_nn with hp0 | hp_pos
    · have hall0 : ∀ a ∈ S, (P a).toReal = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => ENNReal.toReal_nonneg).mp hp0.symm
      rw [← hp0, Finset.sum_congr rfl fun a ha => by rw [hall0 a ha, Real.negMulLog_zero]]
      simp
    · have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
      have hpt (a : α) (_ : a ∈ S) :
          Real.negMulLog (P a).toReal - (P a).toReal * Real.log (S.card : ℝ) +
            (P a).toReal * Real.log pS ≤ pS / (S.card : ℝ) - (P a).toReal := by
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P a)) with h0 | hpos
        · rw [← h0]
          simp only [Real.negMulLog_zero, zero_mul, sub_self, add_zero, sub_zero]
          positivity
        · have hratio_pos : 0 < (pS / (S.card : ℝ)) / (P a).toReal := by positivity
          have hlog := Real.log_le_sub_one_of_pos hratio_pos
          have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
          rw [Real.log_div (by positivity) hpos.ne', Real.log_div hp_pos.ne' hSpos.ne'] at hmul
          have hrhs : (P a).toReal * (pS / (S.card : ℝ) / (P a).toReal - 1) =
              pS / (S.card : ℝ) - (P a).toReal := by field_simp [hpos.ne']
          rw [hrhs] at hmul
          rw [Real.negMulLog]
          linarith
      have hsum := Finset.sum_le_sum hpt
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hSpos.ne'] at hsum
      rw [Real.negMulLog]
      linarith
  let q := ∑ a ∈ E, (P a).toReal
  let Ec := Eᶜ
  have hsum_split : q + ∑ a ∈ Ec, (P a).toReal = 1 := by
    dsimp only [q, Ec]
    rw [Finset.sum_add_sum_compl, PMF.sum_toReal]
  have hEc_sum : ∑ a ∈ Ec, (P a).toReal = 1 - q := by linarith
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := by
    have : 0 ≤ ∑ a ∈ Ec, (P a).toReal := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    linarith
  have hent_split : PMF.entropy P =
      ((∑ a ∈ E, Real.negMulLog (P a).toReal) + (∑ a ∈ Ec, Real.negMulLog (P a).toReal)) /
        Real.log 2 := by
    rw [PMF.entropy_eq_sum]
    congr 1
    exact (Finset.sum_add_sum_compl E _).symm
  have hE_bd := hsub_ent E hE
  have hEc_bd : ∑ a ∈ Ec, Real.negMulLog (P a).toReal ≤
      (1 - q) * Real.log (Fintype.card α : ℝ) + Real.negMulLog (1 - q) := by
    by_cases hEc : Ec.Nonempty
    · have h1 := hsub_ent Ec hEc
      rw [hEc_sum] at h1
      have hcard_le : (Ec.card : ℝ) ≤ (Fintype.card α : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_univ Ec)
      have hlog_le : Real.log (Ec.card : ℝ) ≤ Real.log (Fintype.card α : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hEc.card_pos) hcard_le
      have hmul : (1 - q) * Real.log (Ec.card : ℝ) ≤ (1 - q) * Real.log (Fintype.card α : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le (by linarith)
      linarith
    · have hemp : Ec = ∅ := Finset.not_nonempty_iff_eq_empty.mp hEc
      rw [hemp, Finset.sum_empty] at hEc_sum ⊢
      have h1q : 1 - q = 0 := hEc_sum.symm
      rw [h1q]; simp
  have hbin : Real.negMulLog q + Real.negMulLog (1 - q) ≤ Real.log 2 := by
    have hterm (u : ℝ) (hu : 0 ≤ u) : Real.negMulLog u + u * Real.log (1 / 2) ≤ 1 / 2 - u := by
      rcases eq_or_lt_of_le hu with rfl | hpos
      · simp
      · have hlog := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hpos)
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        rw [Real.log_div (by norm_num) hpos.ne'] at hmul
        have hrhs : u * (1 / 2 / u - 1) = 1 / 2 - u := by field_simp [hpos.ne']
        rw [hrhs] at hmul
        dsimp only [Real.negMulLog]
        linarith
    have h1 := hterm q hq0
    have h2 := hterm (1 - q) (by linarith)
    rw [one_div, Real.log_inv] at h1 h2
    linarith
  have hent_le : PMF.entropy P ≤
      q * Real.logb 2 (E.card : ℝ) + (1 - q) * Real.logb 2 (Fintype.card α : ℝ) + 1 := by
    rw [hent_split, Real.logb, Real.logb]
    rw [div_le_iff₀ hlog2]
    have hrhs : (q * (Real.log (E.card : ℝ) / Real.log 2) +
        (1 - q) * (Real.log (Fintype.card α : ℝ) / Real.log 2) + 1) * Real.log 2 =
        q * Real.log (E.card : ℝ) + (1 - q) * Real.log (Fintype.card α : ℝ) + Real.log 2 := by
      field_simp [hlog2.ne']
    rw [hrhs]
    linarith
  rw [Real.logb_div hNpos.ne' hEpos.ne']
  linarith

/-- **Finite Telescoping Layer-Cake Representation**: any nonnegative real function `f` on a finite
type `α` is an exact nonnegative linear combination of superlevel-set indicators `{x | t ≤ f x}`. -/
private theorem exists_layerCake_decomp {α : Type*} [Finite α] [DecidableEq α]
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∃ (N : ℕ) (w : Fin N → ℝ) (S : Fin N → Finset α),
      (∀ j, 0 ≤ w j) ∧
      (∀ j₁ j₂ : Fin N, j₁.val ≤ j₂.val → S j₂ ⊆ S j₁) ∧
      (∀ x : α, f x = ∑ j : Fin N, w j * if x ∈ S j then 1 else 0) := by
  classical
  let := Fintype.ofFinite α
  let vals : Finset ℝ := Finset.univ.image f ∪ {0}
  let L : List ℝ := vals.sort (· ≤ ·)
  have hgetD (i : ℕ) (hi : i < L.length) : L.getD i 0 = L[i]'hi := by
    simp [List.getD_eq_getElem?_getD, hi]
  have hL_le : L.Pairwise (· ≤ ·) := Finset.pairwise_sort vals (· ≤ ·)
  have hL_nd : L.Pairwise (· ≠ ·) := Finset.sort_nodup vals (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) :=
    (hL_le.and hL_nd).imp fun h => lt_of_le_of_ne h.1 h.2
  have h0_mem : (0 : ℝ) ∈ L := by
    rw [Finset.mem_sort]
    exact mem_union_right _ (mem_singleton_self 0)
  have hL_pos : 0 < L.length := List.length_pos_of_mem h0_mem
  have hL0 : L.getD 0 0 = 0 := by
    rw [hgetD 0 hL_pos]
    obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem h0_mem
    have h0_le : (0 : ℝ) ≤ L[0]'hL_pos := by
      have hm : L[0]'hL_pos ∈ vals := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      rcases mem_union.mp hm with h1 | h2
      · obtain ⟨x, _, hx⟩ := mem_image.mp h1
        rw [← hx]; exact hf x
      · simp [mem_singleton.mp h2]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact hLk
    · have hlt : L[0]'hL_pos < L[k]'hk :=
        List.pairwise_iff_getElem.mp hL_sorted 0 k hL_pos hk hk_pos
      linarith
  let N := L.length - 1
  let w (j : Fin N) : ℝ := L.getD (j.val + 1) 0 - L.getD j.val 0
  let S (j : Fin N) : Finset α := Finset.univ.filter fun x => L.getD (j.val + 1) 0 ≤ f x
  refine ⟨N, w, S, ?_, ?_, ?_⟩
  · intro j
    have hlt : L[j.val]'(by omega) < L[j.val + 1]'(by omega) :=
      List.pairwise_iff_getElem.mp hL_sorted j.val (j.val + 1) (by omega) (by omega) (by omega)
    dsimp only [w]
    rw [hgetD _ (by omega), hgetD _ (by omega)]
    linarith
  · intro j₁ j₂ h12 x hx
    have hle : L.getD (j₁.val + 1) 0 ≤ L.getD (j₂.val + 1) 0 := by
      rw [hgetD _ (by omega), hgetD _ (by omega)]
      rcases eq_or_lt_of_le h12 with hEq | hlt
      · have : j₁ = j₂ := Fin.ext hEq; subst this; exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hL_sorted (j₁.val + 1) (j₂.val + 1)
          (by omega) (by omega) (by omega)).le
    exact mem_filter.mpr ⟨mem_univ _, hle.trans (mem_filter.mp hx).2⟩
  · intro x
    have hfx_mem : f x ∈ L := by
      rw [Finset.mem_sort]
      exact mem_union_left _ (mem_image_of_mem f (mem_univ x))
    obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem hfx_mem
    have htele : ∀ r : ℕ, ∑ j ∈ Finset.range r, (L.getD (j + 1) 0 - L.getD j 0) =
        L.getD r 0 - L.getD 0 0 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ih]; ring
    have hsum_eq : ∑ j : Fin N, w j * (if x ∈ S j then 1 else 0) =
        ∑ j ∈ Finset.range k, (L.getD (j + 1) 0 - L.getD j 0) := by
      have hfin : ∑ j : Fin N, w j * (if x ∈ S j then 1 else 0) =
          ∑ j ∈ Finset.range N,
            if h : j < N then w ⟨j, h⟩ * (if x ∈ S ⟨j, h⟩ then 1 else 0) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < N then
          w ⟨j, h⟩ * (if x ∈ S ⟨j, h⟩ then 1 else 0) else 0)]
        refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
      rw [hfin]
      have hsplit := (Finset.sum_range_add_sum_Ico
        (fun j => if h : j < N then w ⟨j, h⟩ * (if x ∈ S ⟨j, h⟩ then 1 else 0) else 0)
        (show k ≤ N by omega)).symm
      rw [hsplit]
      have hzero : ∑ j ∈ Finset.Ico k N,
          (if h : j < N then w ⟨j, h⟩ * (if x ∈ S ⟨j, h⟩ then 1 else 0) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjN : j < N := (mem_Ico.mp hj).2
        have hkj : k ≤ j := (mem_Ico.mp hj).1
        have hlt : L[k]'hk < L[j + 1]'(by omega) :=
          List.pairwise_iff_getElem.mp hL_sorted k (j + 1) hk (by omega) (by omega)
        have hnot : x ∉ S ⟨j, hjN⟩ := by
          simp only [S, mem_filter, mem_univ, true_and, not_le]
          rw [hgetD _ (by omega)]
          linarith
        simp [hjN, hnot]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := mem_range.mp hj
      have hjN : j < N := by omega
      have hle : L[j + 1]'(by omega) ≤ L[k]'hk := by
        rcases eq_or_lt_of_le (show j + 1 ≤ k by omega) with hEq | hlt
        · subst hEq; exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hL_sorted (j + 1) k (by omega) hk hlt).le
      have hmem : x ∈ S ⟨j, hjN⟩ := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [hgetD _ (by omega)]
        linarith
      simp [hjN, hmem, w]
    rw [hsum_eq, htele k, hgetD k hk, hLk, hL0, sub_zero]

/-- Per-leaf layer-cake bound: for any nonnegative functions `a0, b0 : (Fin d → Bool) → ℝ` and
conditional law `P_cond` matching `ν0 * (a0 * b0) / p_mass` whenever `p_mass > 0`, the `ν0`-mass
is bounded by `20000000` times the `ν1`-mass plus
`(2 / (d / 5000)) * p_mass * (2d - H(P_cond) + 1)`. -/
private theorem per_leaf_layerCake_bound {d : ℕ} (hd : 100000 ≤ d)
    (a0 b0 : (Fin d → Bool) → ℝ) (ha0 : ∀ x, 0 ≤ a0 x) (hb0 : ∀ y, 0 ≤ b0 y)
    (P_cond : PMF ((Fin d → Bool) × (Fin d → Bool)))
    (hP_cond : 0 < (∑ p : (Fin d → Bool) × (Fin d → Bool),
        (ghdNoDist hd p).toReal * (a0 p.1 * b0 p.2)) →
      ∀ p : (Fin d → Bool) × (Fin d → Bool),
        (P_cond p).toReal = (ghdNoDist hd p).toReal * (a0 p.1 * b0 p.2) /
          (∑ q : (Fin d → Bool) × (Fin d → Bool),
            (ghdNoDist hd q).toReal * (a0 q.1 * b0 q.2))) :
    let ν0 := ghdNoDist hd
    let ν1 := ghdYesDist hd
    let p_mass := ∑ p : (Fin d → Bool) × (Fin d → Bool), (ν0 p).toReal * (a0 p.1 * b0 p.2)
    p_mass ≤ (20000000 : ℝ) * (∑ p : (Fin d → Bool) × (Fin d → Bool),
        (ν1 p).toReal * (a0 p.1 * b0 p.2)) +
      (2 / ((d : ℝ) / 5000)) * (p_mass * (2 * (d : ℝ) - PMF.entropy P_cond + 1)) := by
  classical
  intro ν0 ν1 p_mass
  have hpL_nn : 0 ≤ p_mass :=
    Finset.sum_nonneg fun p _ => mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (ha0 p.1) (hb0 p.2))
  have hent_le_2d : PMF.entropy (P_cond) ≤ 2 * (d : ℝ) := by
    refine (PMF.entropy_le_log_card _).trans_eq ?_
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ← pow_add, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
      mul_one]
    push_cast; ring
  rcases eq_or_lt_of_le (hpL_nn) with hp0 | hp_pos
  · rw [← hp0]
    have h1 : 0 ≤ ∑ p : (Fin d → Bool) × (Fin d → Bool), (ν1 p).toReal * (a0 p.1 * b0 p.2) :=
      Finset.sum_nonneg fun p _ =>
        mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (ha0 p.1) (hb0 p.2))
    have h2 : 0 ≤ 2 * (d : ℝ) - PMF.entropy (P_cond) + 1 := by linarith
    positivity
  · obtain ⟨Na, wa, SA, hwa_nn, hSA_anti, ha_eq⟩ := exists_layerCake_decomp (a0) (ha0)
    obtain ⟨Nb, wb, SB, hwb_nn, hSB_anti, hb_eq⟩ := exists_layerCake_decomp (b0) (hb0)
    let smallA : Finset (Fin Na) :=
      Finset.univ.filter fun j => ((SA j).card : ℝ) / (2 : ℝ) ^ d < Real.exp (-(d : ℝ) / 5000)
    let smallB : Finset (Fin Nb) :=
      Finset.univ.filter fun k => ((SB k).card : ℝ) / (2 : ℝ) ^ d < Real.exp (-(d : ℝ) / 5000)
    let bigA : Finset (Fin Na) := Finset.univ \ smallA
    let bigB : Finset (Fin Nb) := Finset.univ \ smallB
    -- Union of all `SA j` with `j ∈ smallA` is contained in a single `S_A` of small density
    have hex_SA : ∃ S_A : Finset (Fin d → Bool),
        ((S_A.card : ℝ) / (2 : ℝ) ^ d < Real.exp (-(d : ℝ) / 5000)) ∧
        (∀ j ∈ smallA, SA j ⊆ S_A) := by
      by_cases hne : smallA.Nonempty
      · let j0 := smallA.min' hne
        refine ⟨SA j0, (mem_filter.mp (min'_mem smallA hne)).2, fun j hj => ?_⟩
        exact hSA_anti j0 j (min'_le smallA j hj)
      · refine ⟨∅, by simp [Real.exp_pos], fun j hj =>
          ((Finset.not_nonempty_iff_eq_empty.mp hne ▸ hj) |> Finset.notMem_empty j).elim⟩
    have hex_SB : ∃ S_B : Finset (Fin d → Bool),
        ((S_B.card : ℝ) / (2 : ℝ) ^ d < Real.exp (-(d : ℝ) / 5000)) ∧
        (∀ k ∈ smallB, SB k ⊆ S_B) := by
      by_cases hne : smallB.Nonempty
      · let k0 := smallB.min' hne
        refine ⟨SB k0, (mem_filter.mp (min'_mem smallB hne)).2, fun k hk => ?_⟩
        exact hSB_anti k0 k (min'_le smallB k hk)
      · refine ⟨∅, by simp [Real.exp_pos], fun k hk =>
          ((Finset.not_nonempty_iff_eq_empty.mp hne ▸ hk) |> Finset.notMem_empty k).elim⟩
    obtain ⟨S_A, hSA_dens, hSA_sub⟩ := hex_SA
    obtain ⟨S_B, hSB_dens, hSB_sub⟩ := hex_SB
    -- Expand `p_mass` via double layer-cake
    have hexpand (ν : PMF ((Fin d → Bool) × (Fin d → Bool))) :
        (∑ p : (Fin d → Bool) × (Fin d → Bool), (ν p).toReal * (a0 p.1 * b0 p.2)) =
          ∑ j : Fin Na, ∑ k : Fin Nb, (wa j * wb k) *
            ∑ p ∈ SA j ×ˢ SB k, (ν p).toReal := by
      have hpt (p : (Fin d → Bool) × (Fin d → Bool)) :
          (ν p).toReal * (a0 p.1 * b0 p.2) =
            ∑ j : Fin Na, ∑ k : Fin Nb, (wa j * wb k) *
              if p ∈ SA j ×ˢ SB k then (ν p).toReal else 0 := by
        rw [ha_eq p.1, hb_eq p.2, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hj : p.1 ∈ SA j <;> by_cases hk : p.2 ∈ SB k <;> simp [hj, hk]; ring
      simp_rw [hpt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    -- Good rectangles: `j ∈ bigA, k ∈ bigB`
    have hrect_good (j : Fin Na) (hj : j ∈ bigA) (k : Fin Nb) (hk : k ∈ bigB) :
        ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal ≤
          (20000000 : ℝ) * ∑ p ∈ SA j ×ˢ SB k, (ν1 p).toReal := by
      have hAj : Real.exp (-(d : ℝ) / 5000) ≤ ((SA j).card : ℝ) / (2 : ℝ) ^ d := by
        have hnot : j ∉ smallA := (mem_sdiff.mp hj).2
        simp only [smallA, mem_filter, mem_univ, true_and, not_lt] at hnot
        exact hnot
      have hBk : Real.exp (-(d : ℝ) / 5000) ≤ ((SB k).card : ℝ) / (2 : ℝ) ^ d := by
        have hnot : k ∉ smallB := (mem_sdiff.mp hk).2
        simp only [smallB, mem_filter, mem_univ, true_and, not_lt] at hnot
        exact hnot
      have hanti := anticoncentration_rectangle hd (SA j) (SB k) hAj hBk
      have hν0_ub : ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal ≤
          (1000 : ℝ) * (((SA j).card : ℝ) * ((SB k).card : ℝ)) / (2 : ℝ) ^ (2 * d) := by
        have hpt (p : (Fin d → Bool) × (Fin d → Bool)) :
            (ν0 p).toReal ≤ (1000 : ℝ) / (2 : ℝ) ^ (2 * d) := by
          dsimp only [ν0, ghdNoDist]
          rw [PMF.uniformOfFinset_apply]
          split_ifs
          · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_eq_one_div,
              div_le_div_iff₀ (Nat.cast_pos.mpr (bandSet_nonempty hd).card_pos) (by positivity)]
            have := bandSet_card_ge hd
            linarith
          · simp only [ENNReal.toReal_zero]; positivity
        calc ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal
            ≤ ∑ _p ∈ SA j ×ˢ SB k, ((1000 : ℝ) / (2 : ℝ) ^ (2 * d)) :=
              Finset.sum_le_sum fun p _ => hpt p
          _ = (1000 : ℝ) * (((SA j).card : ℝ) * ((SB k).card : ℝ)) / (2 : ℝ) ^ (2 * d) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul]; ring
      have hν1_lb : ((((SA j ×ˢ SB k).filter fun p =>
            (1 / 64 : ℝ) * Real.sqrt d ≤ |(signDot p.1 p.2 : ℝ)|).card : ℝ) /
            (2 : ℝ) ^ (2 * d)) ≤ ∑ p ∈ SA j ×ˢ SB k, (ν1 p).toReal := by
        have hcard_far : ((farSet d).card : ℝ) ≤ (2 : ℝ) ^ (2 * d) := by
          have h1 : (farSet d).card ≤ Fintype.card ((Fin d → Bool) × (Fin d → Bool)) :=
            Finset.card_le_univ _
          have h2 : Fintype.card ((Fin d → Bool) × (Fin d → Bool)) = 2 ^ (2 * d) := by
            simp [Fintype.card_fin, two_mul, pow_add]
          exact_mod_cast h1.trans_eq h2
        have hsub : (SA j ×ˢ SB k).filter (fun p =>
              (1 / 64 : ℝ) * Real.sqrt d ≤ |(signDot p.1 p.2 : ℝ)|) ⊆ SA j ×ˢ SB k :=
          filter_subset _ _
        calc (((SA j ×ˢ SB k).filter fun p =>
                (1 / 64 : ℝ) * Real.sqrt d ≤ |(signDot p.1 p.2 : ℝ)|).card : ℝ) /
                (2 : ℝ) ^ (2 * d)
            = ∑ _p ∈ (SA j ×ˢ SB k).filter (fun p =>
                (1 / 64 : ℝ) * Real.sqrt d ≤ |(signDot p.1 p.2 : ℝ)|),
                ((2 : ℝ) ^ (2 * d))⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
          _ ≤ ∑ p ∈ (SA j ×ˢ SB k).filter (fun p =>
                (1 / 64 : ℝ) * Real.sqrt d ≤ |(signDot p.1 p.2 : ℝ)|), (ν1 p).toReal := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpf : p ∈ farSet d := mem_farSet.mpr (mem_filter.mp hp).2
              dsimp only [ν1, ghdYesDist]
              rw [PMF.uniformOfFinset_apply, ite_eq_left hpf, ENNReal.toReal_inv,
                ENNReal.toReal_natCast]
              exact inv_anti₀ (Nat.cast_pos.mpr (farSet_nonempty hd).card_pos) hcard_far
          _ ≤ ∑ p ∈ SA j ×ˢ SB k, (ν1 p).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ENNReal.toReal_nonneg
      have hmul : (1000 : ℝ) * (((SA j).card : ℝ) * ((SB k).card : ℝ)) / (2 : ℝ) ^ (2 * d) ≤
          (20000000 : ℝ) * ((((SA j ×ˢ SB k).filter fun p =>
            (1 / 64 : ℝ) * Real.sqrt d ≤ |(signDot p.1 p.2 : ℝ)|).card : ℝ) /
            (2 : ℝ) ^ (2 * d)) := by
        rw [← mul_div_assoc (20000000 : ℝ)]
        have hnum : (1000 : ℝ) * (((SA j).card : ℝ) * ((SB k).card : ℝ)) ≤
            (20000000 : ℝ) * (((SA j ×ˢ SB k).filter fun p =>
              (1 / 64 : ℝ) * Real.sqrt d ≤ |(signDot p.1 p.2 : ℝ)|).card : ℝ) := by
          have := mul_le_mul_of_nonneg_left hanti (by norm_num : (0 : ℝ) ≤ 20000000)
          linarith
        exact div_le_div_of_nonneg_right hnum (by positivity)
      exact hν0_ub.trans (hmul.trans (mul_le_mul_of_nonneg_left hν1_lb (by norm_num)))
    -- Bad-A and Bad-B contributions via entropy event bound
    have hbadA_le : (∑ j ∈ smallA, ∑ k : Fin Nb, (wa j * wb k) *
          ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal) ≤
        (1 / ((d : ℝ) / 5000)) *
          (p_mass * (2 * (d : ℝ) - PMF.entropy (P_cond) + 1)) := by
      have hle_SA : (∑ j ∈ smallA, ∑ k : Fin Nb, (wa j * wb k) *
            ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal) ≤
          ∑ p ∈ S_A ×ˢ (Finset.univ : Finset (Fin d → Bool)),
            (ν0 p).toReal * (a0 p.1 * b0 p.2) := by
        have hrhs : ∑ p ∈ S_A ×ˢ (Finset.univ : Finset (Fin d → Bool)),
              (ν0 p).toReal * (a0 p.1 * b0 p.2) =
            ∑ j : Fin Na, ∑ k : Fin Nb, (wa j * wb k) *
              ∑ p ∈ (SA j ∩ S_A) ×ˢ SB k, (ν0 p).toReal := by
          have hpt (p : (Fin d → Bool) × (Fin d → Bool)) :
              (ν0 p).toReal * (a0 p.1 * b0 p.2) =
                ∑ j : Fin Na, ∑ k : Fin Nb, (wa j * wb k) *
                  if p ∈ SA j ×ˢ SB k then (ν0 p).toReal else 0 := by
            rw [ha_eq p.1, hb_eq p.2, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hj : p.1 ∈ SA j <;> by_cases hk : p.2 ∈ SB k <;> simp [hj, hk]; ring
          simp_rw [hpt]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum, ← Finset.sum_filter]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext ⟨x, y⟩
          simp only [mem_filter, mem_product, mem_inter, mem_univ]
          tauto
        rw [hrhs]
        calc ∑ j ∈ smallA, ∑ k : Fin Nb, (wa j * wb k) * ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal
            = ∑ j ∈ smallA, ∑ k : Fin Nb, (wa j * wb k) *
                ∑ p ∈ (SA j ∩ S_A) ×ˢ SB k, (ν0 p).toReal := by
              refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.inter_eq_left.mpr (hSA_sub j hj)]
          _ ≤ ∑ j : Fin Na, ∑ k : Fin Nb, (wa j * wb k) *
                ∑ p ∈ (SA j ∩ S_A) ×ˢ SB k, (ν0 p).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg (subset_univ smallA) fun j _ _ =>
                Finset.sum_nonneg fun k _ =>
                  mul_nonneg (mul_nonneg (hwa_nn j) (hwb_nn k))
                    (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      refine hle_SA.trans ?_
      by_cases hSA_ne : S_A.Nonempty
      · let E := S_A ×ˢ (Finset.univ : Finset (Fin d → Bool))
        have hE_ne : E.Nonempty := hSA_ne.product Finset.univ_nonempty
        have hprob_eq : ∑ p ∈ E, (ν0 p).toReal * (a0 p.1 * b0 p.2) =
            p_mass * ∑ p ∈ E, (P_cond p).toReal := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hP_cond hp_pos p, mul_div_cancel₀ _ hp_pos.ne']
        have hent_ev := prob_mul_logb_inv_le (P_cond) E hE_ne
        have hcard_tot : (Fintype.card ((Fin d → Bool) × (Fin d → Bool)) : ℝ) =
            (2 : ℝ) ^ (2 * d) := by
          simp [Fintype.card_fin, two_mul, pow_add]
        have hcard_E : (E.card : ℝ) = (S_A.card : ℝ) * (2 : ℝ) ^ d := by
          simp [E, Fintype.card_fin]
        have hratio : (Fintype.card ((Fin d → Bool) × (Fin d → Bool)) : ℝ) / (E.card : ℝ) =
            (2 : ℝ) ^ d / (S_A.card : ℝ) := by
          rw [hcard_tot, hcard_E, two_mul, pow_add]
          field_simp [(show (2 : ℝ) ^ d ≠ 0 by positivity),
            (Nat.cast_pos.mpr hSA_ne.card_pos).ne']
        have hlog_ge : (d : ℝ) / 5000 ≤
            Real.logb 2
              ((Fintype.card ((Fin d → Bool) × (Fin d → Bool)) : ℝ) / (E.card : ℝ)) := by
          rw [hratio]
          have h1 : Real.exp ((d : ℝ) / 5000) < (2 : ℝ) ^ d / (S_A.card : ℝ) := by
            rw [lt_div_iff₀ (Nat.cast_pos.mpr hSA_ne.card_pos)]
            have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)).mp hSA_dens
            have h3 := mul_lt_mul_of_pos_left h2 (Real.exp_pos ((d : ℝ) / 5000))
            rw [← mul_assoc, ← Real.exp_add, show (d : ℝ) / 5000 + -(d : ℝ) / 5000 = 0 by ring,
              Real.exp_zero, one_mul] at h3
            linarith
          have hlog2_lt : Real.log 2 < 1 := by
            have h2lt : (2 : ℝ) < Real.exp 1 := by
              linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
            have := Real.log_lt_log (by norm_num) h2lt
            rwa [Real.log_exp] at this
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
          rw [Real.logb]
          have hln : (d : ℝ) / 5000 < Real.log ((2 : ℝ) ^ d / (S_A.card : ℝ)) := by
            have := Real.log_lt_log (Real.exp_pos _) h1
            rwa [Real.log_exp] at this
          have hdiv : Real.log ((2 : ℝ) ^ d / (S_A.card : ℝ)) ≤
              Real.log ((2 : ℝ) ^ d / (S_A.card : ℝ)) / Real.log 2 := by
            rw [le_div_iff₀ hlog2_pos]
            have hln_pos : 0 < Real.log ((2 : ℝ) ^ d / (S_A.card : ℝ)) := by
              have : (0 : ℝ) < (d : ℝ) / 5000 := by positivity
              linarith
            nlinarith
          linarith
        have hlog_card : Real.logb 2 (Fintype.card ((Fin d → Bool) × (Fin d → Bool)) : ℝ) =
            2 * (d : ℝ) := by
          rw [hcard_tot, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
          push_cast; ring
        rw [hlog_card] at hent_ev
        have hPE_le : (∑ p ∈ E, (P_cond p).toReal) * ((d : ℝ) / 5000) ≤
            2 * (d : ℝ) - PMF.entropy (P_cond) + 1 :=
          (mul_le_mul_of_nonneg_left hlog_ge
            (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).trans hent_ev
        rw [hprob_eq]
        have hd5 : (0 : ℝ) < (d : ℝ) / 5000 := by positivity
        have hdiv := (le_div_iff₀ hd5).mpr hPE_le
        have hmul := mul_le_mul_of_nonneg_left hdiv hp_pos.le
        simpa [one_div, mul_div_assoc, div_eq_inv_mul, mul_comm, mul_left_comm,
          mul_assoc] using hmul
      · have hemp : S_A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSA_ne
        rw [hemp, Finset.empty_product, Finset.sum_empty]
        have h2 : 0 ≤ 2 * (d : ℝ) - PMF.entropy (P_cond) + 1 := by
          linarith
        positivity
    have hbadB_le : (∑ j : Fin Na, ∑ k ∈ smallB, (wa j * wb k) *
          ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal) ≤
        (1 / ((d : ℝ) / 5000)) *
          (p_mass * (2 * (d : ℝ) - PMF.entropy (P_cond) + 1)) := by
      have hle_SB : (∑ j : Fin Na, ∑ k ∈ smallB, (wa j * wb k) *
            ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal) ≤
          ∑ p ∈ (Finset.univ : Finset (Fin d → Bool)) ×ˢ S_B,
            (ν0 p).toReal * (a0 p.1 * b0 p.2) := by
        have hrhs : ∑ p ∈ (Finset.univ : Finset (Fin d → Bool)) ×ˢ S_B,
              (ν0 p).toReal * (a0 p.1 * b0 p.2) =
            ∑ j : Fin Na, ∑ k : Fin Nb, (wa j * wb k) *
              ∑ p ∈ SA j ×ˢ (SB k ∩ S_B), (ν0 p).toReal := by
          have hpt (p : (Fin d → Bool) × (Fin d → Bool)) :
              (ν0 p).toReal * (a0 p.1 * b0 p.2) =
                ∑ j : Fin Na, ∑ k : Fin Nb, (wa j * wb k) *
                  if p ∈ SA j ×ˢ SB k then (ν0 p).toReal else 0 := by
            rw [ha_eq p.1, hb_eq p.2, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hj : p.1 ∈ SA j <;> by_cases hk : p.2 ∈ SB k <;> simp [hj, hk]; ring
          simp_rw [hpt]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum, ← Finset.sum_filter]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext ⟨x, y⟩
          simp only [mem_filter, mem_product, mem_inter, mem_univ, true_and]
          tauto
        rw [hrhs]
        refine Finset.sum_le_sum fun j _ => ?_
        calc ∑ k ∈ smallB, (wa j * wb k) * ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal
            = ∑ k ∈ smallB, (wa j * wb k) * ∑ p ∈ SA j ×ˢ (SB k ∩ S_B), (ν0 p).toReal := by
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [Finset.inter_eq_left.mpr (hSB_sub k hk)]
          _ ≤ ∑ k : Fin Nb, (wa j * wb k) * ∑ p ∈ SA j ×ˢ (SB k ∩ S_B), (ν0 p).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg (subset_univ smallB) fun k _ _ =>
                mul_nonneg (mul_nonneg (hwa_nn j) (hwb_nn k))
                  (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      refine hle_SB.trans ?_
      by_cases hSB_ne : S_B.Nonempty
      · let E := (Finset.univ : Finset (Fin d → Bool)) ×ˢ S_B
        have hE_ne : E.Nonempty := Finset.univ_nonempty.product hSB_ne
        have hprob_eq : ∑ p ∈ E, (ν0 p).toReal * (a0 p.1 * b0 p.2) =
            p_mass * ∑ p ∈ E, (P_cond p).toReal := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hP_cond hp_pos p, mul_div_cancel₀ _ hp_pos.ne']
        have hent_ev := prob_mul_logb_inv_le (P_cond) E hE_ne
        have hcard_tot : (Fintype.card ((Fin d → Bool) × (Fin d → Bool)) : ℝ) =
            (2 : ℝ) ^ (2 * d) := by
          simp [Fintype.card_fin, two_mul, pow_add]
        have hcard_E : (E.card : ℝ) = (2 : ℝ) ^ d * (S_B.card : ℝ) := by
          simp [E, Fintype.card_fin]
        have hratio : (Fintype.card ((Fin d → Bool) × (Fin d → Bool)) : ℝ) / (E.card : ℝ) =
            (2 : ℝ) ^ d / (S_B.card : ℝ) := by
          rw [hcard_tot, hcard_E, two_mul, pow_add]
          field_simp [(show (2 : ℝ) ^ d ≠ 0 by positivity),
            (Nat.cast_pos.mpr hSB_ne.card_pos).ne']
        have hlog_ge : (d : ℝ) / 5000 ≤
            Real.logb 2
              ((Fintype.card ((Fin d → Bool) × (Fin d → Bool)) : ℝ) / (E.card : ℝ)) := by
          rw [hratio]
          have h1 : Real.exp ((d : ℝ) / 5000) < (2 : ℝ) ^ d / (S_B.card : ℝ) := by
            rw [lt_div_iff₀ (Nat.cast_pos.mpr hSB_ne.card_pos)]
            have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)).mp hSB_dens
            have h3 := mul_lt_mul_of_pos_left h2 (Real.exp_pos ((d : ℝ) / 5000))
            rw [← mul_assoc, ← Real.exp_add, show (d : ℝ) / 5000 + -(d : ℝ) / 5000 = 0 by ring,
              Real.exp_zero, one_mul] at h3
            linarith
          have hlog2_lt : Real.log 2 < 1 := by
            have h2lt : (2 : ℝ) < Real.exp 1 := by
              linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
            have := Real.log_lt_log (by norm_num) h2lt
            rwa [Real.log_exp] at this
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
          rw [Real.logb]
          have hln : (d : ℝ) / 5000 < Real.log ((2 : ℝ) ^ d / (S_B.card : ℝ)) := by
            have := Real.log_lt_log (Real.exp_pos _) h1
            rwa [Real.log_exp] at this
          have hdiv : Real.log ((2 : ℝ) ^ d / (S_B.card : ℝ)) ≤
              Real.log ((2 : ℝ) ^ d / (S_B.card : ℝ)) / Real.log 2 := by
            rw [le_div_iff₀ hlog2_pos]
            have hln_pos : 0 < Real.log ((2 : ℝ) ^ d / (S_B.card : ℝ)) := by
              have : (0 : ℝ) < (d : ℝ) / 5000 := by positivity
              linarith
            nlinarith
          linarith
        have hlog_card : Real.logb 2 (Fintype.card ((Fin d → Bool) × (Fin d → Bool)) : ℝ) =
            2 * (d : ℝ) := by
          rw [hcard_tot, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
          push_cast; ring
        rw [hlog_card] at hent_ev
        have hPE_le : (∑ p ∈ E, (P_cond p).toReal) * ((d : ℝ) / 5000) ≤
            2 * (d : ℝ) - PMF.entropy (P_cond) + 1 :=
          (mul_le_mul_of_nonneg_left hlog_ge
            (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).trans hent_ev
        rw [hprob_eq]
        have hd5 : (0 : ℝ) < (d : ℝ) / 5000 := by positivity
        have hdiv := (le_div_iff₀ hd5).mpr hPE_le
        have hmul := mul_le_mul_of_nonneg_left hdiv hp_pos.le
        simpa [one_div, mul_div_assoc, div_eq_inv_mul, mul_comm, mul_left_comm,
          mul_assoc] using hmul
      · have hemp : S_B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSB_ne
        rw [hemp, Finset.product_empty, Finset.sum_empty]
        have h2 : 0 ≤ 2 * (d : ℝ) - PMF.entropy (P_cond) + 1 := by
          linarith
        positivity
    -- Combine GOOD + BAD_A + BAD_B
    have hsplit_all : p_mass ≤
        (∑ j ∈ bigA, ∑ k ∈ bigB, (wa j * wb k) * ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal) +
        (∑ j ∈ smallA, ∑ k : Fin Nb, (wa j * wb k) * ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal) +
        (∑ j : Fin Na, ∑ k ∈ smallB, (wa j * wb k) * ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal) := by
      dsimp only [p_mass]
      rw [hexpand ν0]
      have h1 : (∑ j : Fin Na, ∑ k : Fin Nb, (wa j * wb k) * ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal) =
          (∑ j ∈ smallA, ∑ k : Fin Nb, (wa j * wb k) * ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal) +
          (∑ j ∈ bigA, ∑ k : Fin Nb, (wa j * wb k) * ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal) := by
        dsimp only [bigA]
        rw [add_comm, Finset.sum_sdiff (subset_univ smallA)]
      have h2 : (∑ j ∈ bigA, ∑ k : Fin Nb, (wa j * wb k) * ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal) =
          (∑ j ∈ bigA, ∑ k ∈ smallB, (wa j * wb k) * ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal) +
          (∑ j ∈ bigA, ∑ k ∈ bigB, (wa j * wb k) * ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [bigB]
        rw [add_comm, Finset.sum_sdiff (subset_univ smallB)]
      have h3 : (∑ j ∈ bigA, ∑ k ∈ smallB, (wa j * wb k) * ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal) ≤
          (∑ j : Fin Na, ∑ k ∈ smallB, (wa j * wb k) * ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal) :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ bigA) fun j _ _ =>
          Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hwa_nn j) (hwb_nn k))
            (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      linarith
    have hgood_sum :
        (∑ j ∈ bigA, ∑ k ∈ bigB, (wa j * wb k) * ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal) ≤
        (20000000 : ℝ) * ∑ p : (Fin d → Bool) × (Fin d → Bool),
          (ν1 p).toReal * (a0 p.1 * b0 p.2) := by
      rw [hexpand ν1, Finset.mul_sum]
      calc ∑ j ∈ bigA, ∑ k ∈ bigB, (wa j * wb k) * ∑ p ∈ SA j ×ˢ SB k, (ν0 p).toReal
          ≤ ∑ j ∈ bigA, ∑ k ∈ bigB,
              (wa j * wb k) * ((20000000 : ℝ) * ∑ p ∈ SA j ×ˢ SB k, (ν1 p).toReal) :=
            Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk =>
              mul_le_mul_of_nonneg_left (hrect_good j hj k hk) (mul_nonneg (hwa_nn j) (hwb_nn k))
        _ = ∑ j ∈ bigA, (20000000 : ℝ) * ∑ k ∈ bigB,
              (wa j * wb k) * ∑ p ∈ SA j ×ˢ SB k, (ν1 p).toReal := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ ∑ j ∈ bigA, (20000000 : ℝ) * ∑ k : Fin Nb,
              (wa j * wb k) * ∑ p ∈ SA j ×ˢ SB k, (ν1 p).toReal :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ bigB) fun k _ _ =>
                mul_nonneg (mul_nonneg (hwa_nn j) (hwb_nn k))
                  (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)) (by norm_num)
        _ ≤ ∑ j : Fin Na, (20000000 : ℝ) * ∑ k : Fin Nb,
              (wa j * wb k) * ∑ p ∈ SA j ×ˢ SB k, (ν1 p).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg (subset_univ bigA) fun j _ _ =>
              mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ =>
                mul_nonneg (mul_nonneg (hwa_nn j) (hwb_nn k))
                  (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
    have hbad_add :
        (1 / ((d : ℝ) / 5000)) *
            (p_mass * (2 * (d : ℝ) - PMF.entropy (P_cond) + 1)) +
        (1 / ((d : ℝ) / 5000)) *
            (p_mass * (2 * (d : ℝ) - PMF.entropy (P_cond) + 1)) =
        (2 / ((d : ℝ) / 5000)) *
            (p_mass * (2 * (d : ℝ) - PMF.entropy (P_cond) + 1)) := by ring
    linarith

/-- **Single-Coordinate Factorized Transcript Bound**: for any factorized transcript distribution
`Pr[Π = ℓ | x, y] = a ℓ x * b ℓ y` and any subset `L0` of `0`-output leaves, the `ν_0`-mass of `L0`
is controlled by `20000000` times its `ν_1`-mass plus `O((IC_int + 21) / d)`. -/
theorem factorized_transcript_bound {d : ℕ} (hd : 100000 ≤ d)
    {L : Type*} [Fintype L] (L0 : Finset L)
    (a b : L → (Fin d → Bool) → ℝ)
    (ha : ∀ ℓ x, 0 ≤ a ℓ x) (hb : ∀ ℓ y, 0 ≤ b ℓ y)
    (hsum1 : ∀ x y, ∑ ℓ : L, a ℓ x * b ℓ y = 1)
    (joint : PMF ((Fin d → Bool) × (Fin d → Bool) × L))
    (hjoint : ∀ x y ℓ,
      joint (x, y, ℓ) = ghdNoDist hd (x, y) * ENNReal.ofReal (a ℓ x * b ℓ y)) :
    (∑ ℓ ∈ L0, ∑ p : (Fin d → Bool) × (Fin d → Bool),
        (ghdNoDist hd p).toReal * (a ℓ p.1 * b ℓ p.2)) ≤
      (20000000 : ℝ) * (∑ ℓ ∈ L0, ∑ p : (Fin d → Bool) × (Fin d → Bool),
        (ghdYesDist hd p).toReal * (a ℓ p.1 * b ℓ p.2)) +
      (2 / ((d : ℝ) / 5000)) * (internalInfoCost joint + 21) := by
  classical
  let ν0 := ghdNoDist hd
  let ν1 := ghdYesDist hd
  let pL (ℓ : L) : ℝ :=
    ∑ p : (Fin d → Bool) × (Fin d → Bool), (ν0 p).toReal * (a ℓ p.1 * b ℓ p.2)
  have hpL_nn (ℓ : L) : 0 ≤ pL ℓ :=
    Finset.sum_nonneg fun p _ => mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (ha ℓ p.1) (hb ℓ p.2))
  -- Marginal law of `(x, y)` in `joint` is `ν0`, and marginal of `ℓ` has real mass `pL ℓ`
  let jointPair : PMF (L × ((Fin d → Bool) × (Fin d → Bool))) :=
    joint.map fun q => (q.2.2, (q.1, q.2.1))
  have hmarg_L (ℓ : L) : ((jointPair.map Prod.fst) ℓ).toReal = pL ℓ := by
    have h1 : (jointPair.map Prod.fst) ℓ = ∑ p : (Fin d → Bool) × (Fin d → Bool),
        joint (p.1, p.2, ℓ) := by
      have hcomp : jointPair.map Prod.fst = joint.map fun q => q.2.2 := by
        dsimp only [jointPair]; rw [PMF.map_comp]; rfl
      rw [hcomp, PMF.map_apply, tsum_fintype]
      have hpair : ∑ q : (Fin d → Bool) × (Fin d → Bool) × L,
            (if ℓ = q.2.2 then joint q else 0) =
          ∑ p : (Fin d → Bool) × (Fin d → Bool), ∑ ℓ' : L,
            if ℓ = ℓ' then joint (p.1, p.2, ℓ') else 0 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _
      rw [hpair]
      refine Finset.sum_congr rfl fun p _ => by simp
    rw [h1, ENNReal.toReal_sum fun p _ => PMF.apply_ne_top joint _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hjoint p.1 p.2 ℓ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (ha ℓ p.1) (hb ℓ p.2))]
  have hmarg_XY : jointPair.map Prod.snd = ν0 := by
    ext ⟨x, y⟩
    have hcomp : jointPair.map Prod.snd = joint.map fun q => (q.1, q.2.1) := by
      dsimp only [jointPair]; rw [PMF.map_comp]; rfl
    rw [hcomp, PMF.map_apply, tsum_fintype]
    have hsplit : (∑ q : (Fin d → Bool) × (Fin d → Bool) × L,
          if (x, y) = (q.1, q.2.1) then joint q else 0) = ∑ ℓ : L, joint (x, y, ℓ) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have h2 (x' : Fin d → Bool) :
          (∑ y' : Fin d → Bool, ∑ ℓ : L, if (x, y) = (x', y') then joint (x', y', ℓ) else 0) =
          if x = x' then ∑ ℓ : L, joint (x', y, ℓ) else 0 := by
        by_cases hx : x = x'
        · subst hx
          simp only [Prod.mk.injEq, true_and, ite_true]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ => by simp
        · simp [hx]
      simp_rw [h2]
      simp
    convert hsplit.trans _
    · simp_rw [hjoint, ← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
        (fun ℓ _ => mul_nonneg (ha ℓ x) (hb ℓ y)), hsum1 x y, ENNReal.ofReal_one, mul_one]
      rfl
  -- Conditional law `P_ℓ := PMF.conditionalSnd jointPair ℓ` when `pL ℓ > 0`
  have hcond_apply (ℓ : L) (hp : 0 < pL ℓ) (p : (Fin d → Bool) × (Fin d → Bool)) :
      (PMF.conditionalSnd jointPair ℓ p).toReal =
        (ν0 p).toReal * (a ℓ p.1 * b ℓ p.2) / pL ℓ := by
    have hjp : jointPair (ℓ, p) = joint (p.1, p.2, ℓ) := by
      rcases p with ⟨px, py⟩
      dsimp only [jointPair]
      rw [PMF.map_apply, tsum_fintype]
      convert (show (∑ q : (Fin d → Bool) × (Fin d → Bool) × L,
            if (ℓ, (px, py)) = (q.2.2, (q.1, q.2.1)) then joint q else 0) =
            joint (px, py, ℓ) by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have h2 (x' : Fin d → Bool) :
            (∑ y' : Fin d → Bool, ∑ ℓ' : L,
                if (ℓ, (px, py)) = (ℓ', (x', y')) then joint (x', y', ℓ') else 0) =
              if x' = px then joint (px, py, ℓ) else 0 := by
          by_cases hx : x' = px
          · subst x'
            have h3 (y' : Fin d → Bool) :
                (∑ ℓ' : L, if (ℓ, (px, py)) = (ℓ', (px, y')) then joint (px, y', ℓ') else 0) =
                  if y' = py then joint (px, py, ℓ) else 0 := by
              by_cases hy : y' = py
              · subst y'; simp [Prod.mk.injEq]
              · simp [Prod.mk.injEq, hy, Ne.symm hy]
            simp_rw [h3]; simp
          · simp [Prod.mk.injEq, hx, Ne.symm hx]
        simp_rw [h2]; simp)
    have hmul := congrArg ENNReal.toReal (PMF.marginal_mul_conditionalSnd jointPair ℓ p)
    rw [ENNReal.toReal_mul, hmarg_L, hjp, hjoint, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (ha ℓ p.1) (hb ℓ p.2))] at hmul
    exact (eq_div_iff hp.ne').mpr (by linarith)
  -- Per-leaf layer-cake bound
  have hper_leaf (ℓ : L) :
      pL ℓ ≤ (20000000 : ℝ) * (∑ p : (Fin d → Bool) × (Fin d → Bool),
          (ν1 p).toReal * (a ℓ p.1 * b ℓ p.2)) +
        (2 / ((d : ℝ) / 5000)) *
          (pL ℓ * (2 * (d : ℝ) - PMF.entropy (PMF.conditionalSnd jointPair ℓ) + 1)) :=
    per_leaf_layerCake_bound hd (a ℓ) (b ℓ) (ha ℓ) (hb ℓ) (PMF.conditionalSnd jointPair ℓ)
      (hcond_apply ℓ)
  -- Sum over `ℓ ∈ L0`, extend entropy deficit to all `ℓ : L`, and apply
  -- `externalInfoCost_sub_internalInfoCost`
  have hsum_ent : ∑ ℓ : L, pL ℓ * (2 * (d : ℝ) - PMF.entropy (PMF.conditionalSnd jointPair ℓ) + 1) ≤
      internalInfoCost joint + 21 := by
    have hpL_sum : ∑ ℓ : L, pL ℓ = 1 := by
      simp_rw [← hmarg_L, PMF.sum_toReal]
    have hcond_ent : ∑ ℓ : L, pL ℓ * PMF.entropy (PMF.conditionalSnd jointPair ℓ) =
        PMF.conditionalEntropy jointPair := by
      rw [PMF.conditionalEntropy_eq_sum]
      exact Finset.sum_congr rfl fun ℓ _ => by rw [hmarg_L]
    have hmi_ext : PMF.entropy ν0 - PMF.conditionalEntropy jointPair = externalInfoCost joint := by
      have hl : joint = joint.map fun q => (q.1, q.2.1, q.2.2) := (PMF.map_id joint).symm
      have h1 : externalInfoCost joint = PMF.mutualInfo (jointPair.map Prod.swap) := by
        conv_lhs => rw [hl]
        rw [externalInfoCost_map]
        congr 1
        dsimp only [jointPair]; rw [PMF.map_comp]; rfl
      have hswap : PMF.mutualInfo (jointPair.map Prod.swap) = PMF.mutualInfo jointPair := by
        have hid1 : jointPair.map Prod.swap = jointPair.map fun p => (p.2, p.1) := rfl
        have hid2 : jointPair = jointPair.map fun p => (p.1, p.2) := (PMF.map_id jointPair).symm
        rw [hid1, PMF.mutualInfo_map]
        conv_rhs => rw [hid2, PMF.mutualInfo_map]
        have hent : PMF.entropy (jointPair.map fun p => (p.2, p.1)) =
            PMF.entropy (jointPair.map fun p => (p.1, p.2)) := by
          rw [← hid2, ← hid1, PMF.entropy_map_of_injective _ Prod.swap_injective]
        rw [hent]
        ring
      rw [h1, hswap, PMF.mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, hmarg_XY]
    have hsub_ic := externalInfoCost_sub_internalInfoCost joint
    have hxy_marg : joint.map (fun (x, y, _) => (x, y)) = ν0 := by
      have : joint.map (fun (x, y, _) => (x, y)) = jointPair.map Prod.snd := by
        rw [PMF.map_comp]; rfl
      rw [this, hmarg_XY]
    rw [hxy_marg] at hsub_ic
    have hcmi_nn := PMF.condMutualInfo_nonneg (joint.map fun (x, y, t) => (t, x, y))
    have hext_le : externalInfoCost joint ≤ internalInfoCost joint + 10 := by
      linarith [mutualInfo_ghdNoDist_le hd]
    have hsum_eq : ∑ ℓ : L,
          pL ℓ * (2 * (d : ℝ) - PMF.entropy (PMF.conditionalSnd jointPair ℓ) + 1) =
        (2 * (d : ℝ) - PMF.entropy ν0) + externalInfoCost joint + 1 := by
      have h1 : ∑ ℓ : L, pL ℓ * (2 * (d : ℝ) - PMF.entropy (PMF.conditionalSnd jointPair ℓ) + 1) =
          (∑ ℓ : L, pL ℓ) * (2 * (d : ℝ) + 1) -
            ∑ ℓ : L, pL ℓ * PMF.entropy (PMF.conditionalSnd jointPair ℓ) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ℓ _ => by ring
      rw [h1, hpL_sum, one_mul, hcond_ent]
      linarith
    rw [hsum_eq]
    linarith [two_mul_sub_entropy_ghdNoDist_le hd]
  calc ∑ ℓ ∈ L0, pL ℓ
      ≤ ∑ ℓ ∈ L0, ((20000000 : ℝ) * (∑ p, (ν1 p).toReal * (a ℓ p.1 * b ℓ p.2)) +
          (2 / ((d : ℝ) / 5000)) *
            (pL ℓ * (2 * (d : ℝ) - PMF.entropy (PMF.conditionalSnd jointPair ℓ) + 1))) :=
        Finset.sum_le_sum fun ℓ _ => hper_leaf ℓ
    _ = (20000000 : ℝ) * (∑ ℓ ∈ L0, ∑ p, (ν1 p).toReal * (a ℓ p.1 * b ℓ p.2)) +
        (2 / ((d : ℝ) / 5000)) * ∑ ℓ ∈ L0,
          pL ℓ * (2 * (d : ℝ) - PMF.entropy (PMF.conditionalSnd jointPair ℓ) + 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (20000000 : ℝ) * (∑ ℓ ∈ L0, ∑ p, (ν1 p).toReal * (a ℓ p.1 * b ℓ p.2)) +
        (2 / ((d : ℝ) / 5000)) * ∑ ℓ : L,
          pL ℓ * (2 * (d : ℝ) - PMF.entropy (PMF.conditionalSnd jointPair ℓ) + 1) := by
        gcongr
        · intro ℓ _ _
          have hle2d : PMF.entropy (PMF.conditionalSnd jointPair ℓ) ≤ 2 * (d : ℝ) := by
            refine (PMF.entropy_le_log_card _).trans_eq ?_
            simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              ← pow_add, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
              Real.logb_self_eq_one one_lt_two, mul_one]
            push_cast; ring
          have : 0 ≤ 2 * (d : ℝ) - PMF.entropy (PMF.conditionalSnd jointPair ℓ) + 1 := by linarith
          exact mul_nonneg (hpL_nn ℓ) this
        · exact subset_univ L0
    _ ≤ (20000000 : ℝ) * (∑ ℓ ∈ L0, ∑ p, (ν1 p).toReal * (a ℓ p.1 * b ℓ p.2)) +
        (2 / ((d : ℝ) / 5000)) * (internalInfoCost joint + 21) := by gcongr

end EntropyAndLayerCake

end Papers.arxiv_2102_08476

end
