module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rezki Chemlal, "A note on combining chaotic
   dynamical systems using the fuzzy logic XOR operator", arXiv:2101.00053,
   https://arxiv.org/abs/2101.00053. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.DevaneyChaos
public import PaperLib.Dynamics.Topological.Expansivity
public import Papers.arxiv_2101_00053.Defs
public import Papers.arxiv_2101_00053.Prop3Conjugacy
public import Papers.arxiv_2101_00053.Prop3LiteralRefutation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Strengthened Refutation of Proposition 9 (Bounded Distortion and Mirror Symmetry)

This module formally refutes Proposition 9 of Chemlal (Section 3.3) under standard Lean axioms
alone (`propext`, `Classical.choice`, `Quot.sound`), building on the literal $k = 1$ refutation
(`Prop3LiteralRefutation`) and the smooth odd-symmetric $2$-branch witness (`Prop3Conjugacy`).

## Main results

- **Strengthened $k = 2$ counterexample** (`prop3H`, `prop3HPartition`,
  `refute_prop3_strengthened`): even when $f_2, g_2$ are $C^2$ two-branch, Devaney chaotic on
  $[0, 1]$, and satisfy `HasBoundedIterateDistortion` for all $n \ge 1$, `prop3H` traps
  $[3 / 16, 5 / 24]$ around the attracting fixed point $1 / 5$ with Lipschitz constant $4 / 9$,
  fails transitivity, sensitivity, positive expansivity, and Devaney chaos, and violates
  `HasBoundedIterateDistortion` on its $4$-branch partition.
- **Non-vacuity** (`prop3_hypotheses_nonvacuous`): `(Dynamics.tentMap, invertedTentMap)` witnesses
  joint satisfiability of the standing Proposition 9 hypotheses.
-/

public section

namespace Papers.arxiv_2101_00053

open Set

/-! ### 1. Strengthened refutation for `prop3H` -/

section StrengthenedRefutation

/-- Fuzzy XOR combination `mapXor prop3MapF prop3MapG` of the smooth 2-branch chaotic maps. -/
noncomputable def prop3H (x : ℝ) : ℝ :=
  mapXor prop3MapF prop3MapG x

/-- Definitional unfolding of `prop3H`. -/
theorem prop3H_def : prop3H = mapXor prop3MapF prop3MapG := by rfl

/-- Pointwise evaluation formula for `prop3H`. -/
@[simp, grind =]
theorem prop3H_apply (x : ℝ) : prop3H x = mapXor prop3MapF prop3MapG x := by rfl

/-- `prop3H` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_prop3H_unitIcc : MapsTo prop3H (Icc 0 1) (Icc 0 1) := by
  rw [prop3H_def]; exact mapsTo_mapXor_unitIcc mapsTo_prop3MapF_unitIcc mapsTo_prop3MapG_unitIcc

/-- `prop3H` is continuous on $\mathbb{R}$. -/
theorem continuous_prop3H : Continuous prop3H := by
  rw [prop3H_def]; exact continuous_mapXor continuous_prop3MapF continuous_prop3MapG

private lemma prop3Phi_quarter_bounds :
    0 < prop3Phi (1 / 4) ∧ prop3Phi (1 / 4) < 1 / 2 ∧
      1 / 2 < prop3Phi (3 / 4) ∧ prop3Phi (3 / 4) < 1 :=
  ⟨prop3Phi_zero ▸ strictMono_prop3Phi (by norm_num),
   prop3Phi_half ▸ strictMono_prop3Phi (by norm_num),
   prop3Phi_half ▸ strictMono_prop3Phi (by norm_num),
   prop3Phi_one ▸ strictMono_prop3Phi (by norm_num)⟩

private lemma quarter_lt_prop3Phi_quarter : 1 / 4 < prop3Phi (1 / 4) := by
  conv_lhs => rw [← prop3Phi_prop3Psi (1 / 4)]
  exact strictMono_prop3Phi (by rw [prop3Psi_apply]; norm_num)

private lemma prop3H_eq_of_Icc_q1 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ prop3Phi (1 / 4)) :
    prop3H x = 1 - 2 * prop3Phi (2 * prop3Psi x) := by
  have hle_half : x ≤ 1 / 2 := hx1.trans prop3Phi_quarter_bounds.2.1.le
  have hpsi : prop3Psi x ∈ Icc (0 : ℝ) (1 / 4) :=
    ⟨prop3Psi_zero ▸ strictMono_prop3Psi.monotone hx0,
     by rw [← prop3Psi_prop3Phi (1 / 4)]; exact strictMono_prop3Psi.monotone hx1⟩
  have hf : prop3MapF x = prop3Phi (2 * prop3Psi x) := by
    rw [prop3MapF_apply, Dynamics.tentMap_of_le_half (by linarith [hpsi.2])]
  have hf_le : prop3MapF x ≤ 1 / 2 := by
    rw [hf, ← prop3Phi_half]; exact strictMono_prop3Phi.monotone (by linarith [hpsi.2])
  rw [prop3H_apply, mapXor_eq_of_isMirrorSymmetric isMirrorSymmetric_prop3MapF_prop3MapG x
    ⟨hx0, by linarith⟩, abs_of_nonpos (sub_nonpos.mpr hf_le), hf]; ring

private lemma prop3MapF_mapsTo_subinterval {x : ℝ} (hx : x ∈ Icc (3 / 16 : ℝ) (5 / 24)) :
    prop3Phi (2 * prop3Psi x) ∈ Icc (19 / 48 : ℝ) (13 / 32) := by
  have h_lo : prop3Psi (19 / 48) ≤ 2 * prop3Psi (3 / 16) := by
    rw [prop3Psi_apply, prop3Psi_apply]; norm_num
  have h_hi : 2 * prop3Psi (5 / 24) ≤ prop3Psi (13 / 32) := by
    rw [prop3Psi_apply, prop3Psi_apply]; norm_num
  refine ⟨?_, ?_⟩
  · rw [← prop3Phi_prop3Psi (19 / 48)]
    exact strictMono_prop3Phi.monotone
      (h_lo.trans (mul_le_mul_of_nonneg_left (strictMono_prop3Psi.monotone hx.1) (by norm_num)))
  · rw [← prop3Phi_prop3Psi (13 / 32)]
    exact strictMono_prop3Phi.monotone
      ((mul_le_mul_of_nonneg_left (strictMono_prop3Psi.monotone hx.2) (by norm_num)).trans h_hi)

private lemma five_twentyfourths_lt_prop3Phi_quarter : 5 / 24 < prop3Phi (1 / 4) := by
  conv_lhs => rw [← prop3Phi_prop3Psi (5 / 24)]
  exact strictMono_prop3Phi (by rw [prop3Psi_apply]; norm_num)

/-- `prop3H` traps the subinterval $[3 / 16, 5 / 24]$. -/
theorem prop3H_mapsTo_subinterval :
    MapsTo prop3H (Icc (3 / 16) (5 / 24)) (Icc (3 / 16) (5 / 24)) := fun x hx ↦ by
  rw [prop3H_eq_of_Icc_q1 (by linarith [hx.1])
    (hx.2.trans five_twentyfourths_lt_prop3Phi_quarter.le)]
  have hphi := prop3MapF_mapsTo_subinterval hx
  exact ⟨by linarith [hphi.2], by linarith [hphi.1]⟩

/-- $1 / 5$ is an exact fixed point of `prop3H`. -/
theorem prop3H_fixed_one_fifth : prop3H (1 / 5) = 1 / 5 := by
  rw [prop3H_eq_of_Icc_q1 (by norm_num)
    ((show (1 / 5 : ℝ) ≤ 1 / 4 by norm_num).trans quarter_lt_prop3Phi_quarter.le),
    show 2 * prop3Psi (1 / 5) = prop3Psi (2 / 5) by rw [prop3Psi_apply, prop3Psi_apply]; norm_num,
    prop3Phi_prop3Psi]; norm_num

private lemma prop3H_iterate_one_fifth (n : ℕ) : prop3H^[n] (1 / 5 : ℝ) = 1 / 5 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, prop3H_fixed_one_fifth]

private lemma prop3H_hasDerivAt_of_mem_Ioo {z : ℝ} (hz : z ∈ Ioo 0 (prop3Phi (1 / 4))) :
    HasDerivAt prop3H (-4 * deriv prop3Psi z / deriv prop3Psi (prop3MapF z)) z := by
  have hev : prop3H =ᶠ[nhds z] fun t ↦ 1 - 2 * prop3Phi (2 * prop3Psi t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht; exact prop3H_eq_of_Icc_q1 ht.1.le ht.2.le
  have hpsi_lt : prop3Psi z < 1 / 2 := by
    have hlt : prop3Psi z < prop3Psi (prop3Phi (1 / 4)) := strictMono_prop3Psi hz.2
    rw [prop3Psi_prop3Phi] at hlt; linarith
  have hmapF : prop3Phi (2 * prop3Psi z) = prop3MapF z := by
    rw [prop3MapF_apply, Dynamics.tentMap_of_le_half hpsi_lt.le]
  have hd1 : HasDerivAt (fun t ↦ 2 * prop3Psi t) (2 * deriv prop3Psi z) z := by
    rw [(hasDerivAt_prop3Psi z).deriv]; exact (hasDerivAt_prop3Psi z).const_mul 2
  have hcomp := (hasDerivAt_prop3Phi (2 * prop3Psi z)).comp z hd1
  rw [hmapF] at hcomp
  exact ((hcomp.const_mul 2).const_sub 1).congr_of_eventuallyEq hev |>.congr_deriv (by ring)

private lemma deriv_prop3Psi_mono_Icc {u v : ℝ} (hu : 9 / 50 ≤ u) (huv : u ≤ v) (hv : v ≤ 1 / 2) :
    deriv prop3Psi u ≤ deriv prop3Psi v := by
  have hf : ∀ t : ℝ, deriv prop3Psi t = 3 / 50 * (1 + (50 * (t - 1 / 2) ^ 2 - 11 / 2) ^ 2) :=
    fun t ↦ by rw [deriv_prop3Psi]; ring
  rw [hf u, hf v]
  have hsq : (v - 1 / 2) ^ 2 ≤ (u - 1 / 2) ^ 2 := by nlinarith
  have hneg : 50 * (u - 1 / 2) ^ 2 - 11 / 2 < 0 := by nlinarith
  nlinarith

/-- `prop3H` is $4 / 9$-Lipschitz on $[3 / 16, 5 / 24]$. -/
theorem prop3H_lipschitzOn_subinterval :
    ∀ x ∈ Icc (3 / 16 : ℝ) (5 / 24), ∀ y ∈ Icc (3 / 16 : ℝ) (5 / 24),
      |prop3H x - prop3H y| ≤ 4 / 9 * |x - y| := fun x hx y hy ↦ by
  have hq1 := five_twentyfourths_lt_prop3Phi_quarter
  have hd : ∀ z ∈ Icc (3 / 16 : ℝ) (5 / 24),
      HasDerivWithinAt prop3H (-4 * deriv prop3Psi z / deriv prop3Psi (prop3MapF z))
        (Icc (3 / 16) (5 / 24)) z := fun z hz ↦
    (prop3H_hasDerivAt_of_mem_Ioo ⟨by linarith [hz.1], hz.2.trans_lt hq1⟩).hasDerivWithinAt
  have hbnd : ∀ z ∈ Icc (3 / 16 : ℝ) (5 / 24),
      ‖-4 * deriv prop3Psi z / deriv prop3Psi (prop3MapF z)‖ ≤ (4 / 9 : ℝ) := fun z hz ↦ by
    have hnum_le : deriv prop3Psi z ≤ 1 / 6 := by
      have h1 := deriv_prop3Psi_mono_Icc (by linarith [hz.1]) hz.2 (by norm_num)
      have h2 : deriv prop3Psi (5 / 24) < 1 / 6 := by rw [deriv_prop3Psi]; norm_num
      linarith
    have hnum_pos : 0 < deriv prop3Psi z := by linarith [three_fiftieths_le_deriv_prop3Psi z]
    have hpsi_le : prop3Psi z ≤ 1 / 4 := by
      rw [← prop3Psi_prop3Phi (1 / 4)]; exact strictMono_prop3Psi.monotone (hz.2.trans hq1.le)
    have hfz : prop3MapF z ∈ Icc (19 / 48 : ℝ) (13 / 32) := by
      rw [prop3MapF_apply, Dynamics.tentMap_of_le_half (by linarith)]
      exact prop3MapF_mapsTo_subinterval hz
    have hden_ge : 3 / 2 ≤ deriv prop3Psi (prop3MapF z) := by
      have h1 := deriv_prop3Psi_mono_Icc (by linarith [hfz.1]) hfz.1 (by linarith [hfz.2])
      have h2 : 3 / 2 < deriv prop3Psi (19 / 48) := by rw [deriv_prop3Psi]; norm_num
      linarith
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_neg (by norm_num : (-4 : ℝ) < 0),
      abs_of_pos hnum_pos, abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
    nlinarith
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (3 / 16 : ℝ) (5 / 24)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbnd hy hx

/-- `prop3H` is not topologically transitive on $[0, 1]$. -/
theorem not_isTopologicallyTransitive_prop3H_Icc
    (hH : MapsTo prop3H (Icc 0 1) (Icc 0 1)) :
    ¬ Dynamics.IsTopologicallyTransitive (hH.restrict prop3H (Icc 0 1) (Icc 0 1)) :=
  not_isTopologicallyTransitive_of_invariant_subset hH prop3H_mapsTo_subinterval
    (Ioo_subset_Icc_self : Ioo (3 / 16 : ℝ) (5 / 24) ⊆ Icc (3 / 16) (5 / 24))
    (fun _ ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩) isOpen_Ioo ⟨1 / 5, by norm_num⟩
    (V₀ := Ioo (1 / 2 : ℝ) 1) (fun _ ⟨h0, h1⟩ ↦ ⟨by linarith, h1.le⟩) isOpen_Ioo
    ⟨3 / 4, by norm_num⟩ (disjoint_left.mpr fun _ hxK hxV ↦ by linarith [hxK.2, hxV.1])

/-- `prop3H` is not positively transitive on $[0, 1]$. -/
theorem not_isPositiveTransitive_prop3H_Icc (hH : MapsTo prop3H (Icc 0 1) (Icc 0 1)) :
    ¬ IsPositiveTransitive (hH.restrict prop3H (Icc 0 1) (Icc 0 1)) :=
  not_isPositiveTransitive_of_invariant_subset hH prop3H_mapsTo_subinterval
    (Ioo_subset_Icc_self : Ioo (3 / 16 : ℝ) (5 / 24) ⊆ Icc (3 / 16) (5 / 24))
    (fun _ ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩) isOpen_Ioo ⟨1 / 5, by norm_num⟩
    (V₀ := Ioo (1 / 2 : ℝ) 1) (fun _ ⟨h0, h1⟩ ↦ ⟨by linarith, h1.le⟩) isOpen_Ioo
    ⟨3 / 4, by norm_num⟩ (disjoint_left.mpr fun _ hxK hxV ↦ by linarith [hxK.2, hxV.1])

/-- `prop3H` is not metric Devaney chaotic on $[0, 1]$. -/
theorem not_isMetricDevaneyChaoticOn_prop3H_Icc :
    ¬ Dynamics.IsMetricDevaneyChaoticOn prop3H (Icc 0 1) := by
  rintro ⟨hH, hch⟩; exact not_isTopologicallyTransitive_prop3H_Icc hH hch.isTopologicallyTransitive

private lemma prop3H_iterate_dist_one_fifth {y : ℝ} (hy : y ∈ Icc (3 / 16 : ℝ) (5 / 24)) (n : ℕ) :
    prop3H^[n] y ∈ Icc (3 / 16 : ℝ) (5 / 24) ∧ |prop3H^[n] y - 1 / 5| ≤ |y - 1 / 5| := by
  induction n with
  | zero => exact ⟨hy, le_rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']; refine ⟨prop3H_mapsTo_subinterval ih.1, ?_⟩
    calc |prop3H (prop3H^[k] y) - 1 / 5|
        = |prop3H (prop3H^[k] y) - prop3H (1 / 5)| := by rw [prop3H_fixed_one_fifth]
      _ ≤ 4 / 9 * |prop3H^[k] y - 1 / 5| :=
        prop3H_lipschitzOn_subinterval _ ih.1 (1 / 5) (by norm_num)
      _ ≤ |y - 1 / 5| := by linarith [abs_nonneg (prop3H^[k] y - 1 / 5), ih.2]

/-- `prop3H` fails pointwise sensitivity at $1 / 5$ on $[0, 1]$. -/
theorem not_isPointwiseSensitive_prop3H_Icc (hH : MapsTo prop3H (Icc 0 1) (Icc 0 1)) :
    ¬ IsPointwiseSensitive (hH.restrict prop3H (Icc 0 1) (Icc 0 1)) := by
  rw [isPointwiseSensitive_iff]; push Not
  refine ⟨⟨1 / 5, by norm_num⟩, fun ε hε ↦ ⟨min (1 / 120) ε, by positivity, fun y hy n ↦ ?_⟩⟩
  rw [Subtype.dist_eq, Real.dist_eq, lt_min_iff] at hy
  have hy_sub : (y : ℝ) ∈ Icc (3 / 16 : ℝ) (5 / 24) := by
    rw [abs_lt] at hy; exact ⟨by linarith, by linarith⟩
  rw [Subtype.dist_eq, coe_restrict_iterate hH n y, coe_restrict_iterate hH n ⟨1 / 5, by norm_num⟩,
    prop3H_iterate_one_fifth n, Real.dist_eq]
  linarith [(prop3H_iterate_dist_one_fifth hy_sub n).2, hy.2]

/-- `prop3H` is not positively expansive on $[0, 1]$. -/
theorem not_isPositivelyExpansive_prop3H_Icc (hH : MapsTo prop3H (Icc 0 1) (Icc 0 1)) :
    ¬ Dynamics.IsPositivelyExpansive (hH.restrict prop3H (Icc 0 1) (Icc 0 1)) := by
  rw [Dynamics.isPositivelyExpansive_iff]; push Not; intro c
  rw [Dynamics.isPositivelyExpansiveWith_iff]; push Not; intro hc
  let δ : ℝ := min (1 / 120) (c / 2)
  have hδ : 0 < δ := by positivity
  have hyI : 1 / 5 + δ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith [min_le_left (1 / 120 : ℝ) (c / 2)]⟩
  have hy_sub : 1 / 5 + δ ∈ Icc (3 / 16 : ℝ) (5 / 24) :=
    ⟨by linarith, by linarith [min_le_left (1 / 120 : ℝ) (c / 2)]⟩
  refine ⟨⟨1 / 5 + δ, hyI⟩, ⟨1 / 5, by norm_num⟩, fun n ↦ ?_,
    fun h ↦ by simp [Subtype.ext_iff] at h; linarith⟩
  rw [Subtype.dist_eq, coe_restrict_iterate hH n ⟨1 / 5 + δ, hyI⟩,
    coe_restrict_iterate hH n ⟨1 / 5, by norm_num⟩, prop3H_iterate_one_fifth n, Real.dist_eq]
  have h2 := (prop3H_iterate_dist_one_fifth hy_sub n).2
  rw [show (1 / 5 + δ : ℝ) - 1 / 5 = δ by ring, abs_of_pos hδ] at h2
  exact h2.trans ((min_le_right (1 / 120 : ℝ) (c / 2)).trans (by linarith))

/-- Four-branch interval partition of $[0, 1]$ associated with `prop3H`. -/
noncomputable def prop3HPartition : IntervalPartition (Icc (0 : ℝ) 1) where
  pieces := {Ico 0 (prop3Phi (1 / 4)), Ico (prop3Phi (1 / 4)) (1 / 2),
    Ico (1 / 2) (prop3Phi (3 / 4)), Icc (prop3Phi (3 / 4)) 1}
  countable := (((countable_singleton _).insert _).insert _).insert _
  nonempty w hw := by
    obtain ⟨hq1, hq1h, hq3h, hq3⟩ := prop3Phi_quarter_bounds
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨0, left_mem_Ico.mpr hq1⟩
    · exact ⟨prop3Phi (1 / 4), left_mem_Ico.mpr hq1h⟩
    · exact ⟨1 / 2, left_mem_Ico.mpr hq3h⟩
    · exact ⟨prop3Phi (3 / 4), left_mem_Icc.mpr hq3.le⟩
  ordConnected w hw := by
    rcases hw with rfl | rfl | rfl | rfl <;> first | exact ordConnected_Ico | exact ordConnected_Icc
  subset w hw := by
    obtain ⟨hq1, hq1h, hq3h, hq3⟩ := prop3Phi_quarter_bounds
    rcases hw with rfl | rfl | rfl | rfl
    · exact Ico_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith))
    · exact Ico_subset_Icc_self.trans (Icc_subset_Icc hq1.le (by linarith))
    · exact Ico_subset_Icc_self.trans (Icc_subset_Icc (by linarith) hq3.le)
    · exact Icc_subset_Icc_left (by linarith)
  pairwiseDisjoint := by
    obtain ⟨_, hq1h, hq3h, _⟩ := prop3Phi_quarter_bounds
    refine (((pairwiseDisjoint_singleton _ _).insert fun w hw _ ↦ ?_).insert
      fun w hw _ ↦ ?_).insert fun w hw _ ↦ ?_
    · rw [mem_singleton_iff] at hw; subst hw
      exact disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
    · rcases hw with rfl | rfl <;> exact disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
    · rcases hw with rfl | rfl | rfl <;>
        exact disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  sUnion_eq := by
    obtain ⟨hq1, hq1h, hq3h, hq3⟩ := prop3Phi_quarter_bounds
    simp only [sUnion_insert, sUnion_singleton]
    rw [Ico_union_Icc_eq_Icc hq3h.le hq3.le, Ico_union_Icc_eq_Icc hq1h.le (by linarith),
      Ico_union_Icc_eq_Icc hq1.le (by linarith)]

/-- Definitional unfolding of `prop3HPartition`. -/
theorem prop3HPartition_def :
    prop3HPartition.pieces = {Ico 0 (prop3Phi (1 / 4)), Ico (prop3Phi (1 / 4)) (1 / 2),
      Ico (1 / 2) (prop3Phi (3 / 4)), Icc (prop3Phi (3 / 4)) 1} := by rfl

/-- Piece membership characterization for `prop3HPartition`. -/
@[simp, grind =]
theorem prop3HPartition_pieces :
    prop3HPartition.pieces = {Ico 0 (prop3Phi (1 / 4)), Ico (prop3Phi (1 / 4)) (1 / 2),
      Ico (1 / 2) (prop3Phi (3 / 4)), Icc (prop3Phi (3 / 4)) 1} := by rfl

private lemma prop3HPartition_finite : prop3HPartition.pieces.Finite :=
  (((finite_singleton _).insert _).insert _).insert _

private lemma prop3HPartition_ncard : prop3HPartition.pieces.ncard = 4 := by
  obtain ⟨hq1, hq1h, hq3h, _⟩ := prop3Phi_quarter_bounds
  rw [prop3HPartition_pieces, ncard_insert_of_notMem, ncard_insert_of_notMem,
    ncard_insert_of_notMem, ncard_singleton]
  · rintro hm; have h0 := left_mem_Ico.mpr hq3h; rw [mem_singleton_iff] at hm; rw [hm] at h0
    linarith [h0.1]
  · rintro (hm | hm) <;> have h0 := left_mem_Ico.mpr hq1h <;> rw [hm] at h0 <;> linarith [h0.1]
  · rintro (hm | hm | hm) <;> have h0 := left_mem_Ico.mpr hq1 <;> rw [hm] at h0 <;> linarith [h0.1]

private lemma prop3H_one_sub (x : ℝ) : prop3H (1 - x) = prop3H x := by
  have hf : prop3MapF (1 - x) = prop3MapF x := by
    rw [prop3MapF_apply, prop3MapF_apply, prop3Psi_one_sub, Dynamics.tentMap_one_sub]
  have hg : prop3MapG (1 - x) = prop3MapG x := by
    rw [prop3MapG_apply, mirrorMap_apply, prop3MapG_apply, mirrorMap_apply, hf]
  rw [prop3H_apply, mapXor_apply, hf, hg, ← mapXor_apply, ← prop3H_apply]

private lemma isDiffeomorphOn_one_sub_dom {f : ℝ → ℝ} {U U' : Set ℝ}
    (hf_sym : ∀ x, f (1 - x) = f x) (h : IsDiffeomorphOn 2 f U (Ioo 0 1))
    (hU : MapsTo (fun x : ℝ ↦ 1 - x) U' U) (hU' : MapsTo (fun x : ℝ ↦ 1 - x) U U') :
    IsDiffeomorphOn 2 f U' (Ioo 0 1) := by
  rw [isDiffeomorphOn_iff] at h ⊢; obtain ⟨g, hfg, hgf, hf, hg⟩ := h
  refine ⟨fun y ↦ 1 - g y, fun x hx ↦ ?_, fun y hy ↦ ?_,
    (hf.comp (contDiffOn_const.sub contDiffOn_id) hU).congr fun x _ ↦ (hf_sym x).symm,
    contDiffOn_const.sub hg⟩
  · have h1 := hfg (1 - x) (hU hx)
    rw [← hf_sym x]; refine ⟨h1.1, ?_⟩; dsimp only; rw [h1.2]; ring
  · have h0 := hgf y hy
    refine ⟨hU' h0.1, ?_⟩; dsimp only; rw [hf_sym (g y)]; exact h0.2

private lemma isDiffeomorphOn_affinePhi2Psi {f : ℝ → ℝ} (U : Set ℝ) {b d : ℝ} (hd : d ≠ 0)
    (hf_eq : ∀ x ∈ U, f x = b + d * prop3Phi (2 * prop3Psi x))
    (hf_img : ∀ x ∈ U, b + d * prop3Phi (2 * prop3Psi x) ∈ Ioo 0 1)
    (hg_img : ∀ y ∈ Ioo 0 1, prop3Phi (prop3Psi ((y - b) / d) / 2) ∈ U) :
    IsDiffeomorphOn 2 f U (Ioo 0 1) := by
  rw [isDiffeomorphOn_iff]
  refine ⟨fun y ↦ prop3Phi (prop3Psi ((y - b) / d) / 2), fun x hx ↦ ⟨?_, ?_⟩,
    fun y hy ↦ ⟨hg_img y hy, ?_⟩, ?_, ?_⟩
  · rw [hf_eq x hx]; exact hf_img x hx
  · dsimp only; rw [hf_eq x hx, add_sub_cancel_left, mul_div_cancel_left₀ _ hd,
      prop3Psi_prop3Phi, mul_div_cancel_left₀ _ (by norm_num), prop3Phi_prop3Psi]
  · rw [hf_eq _ (hg_img y hy), prop3Psi_prop3Phi, mul_div_cancel₀ _ (by norm_num),
      prop3Phi_prop3Psi, mul_div_cancel₀ _ hd]; ring
  · exact (contDiff_const.add (contDiff_const.mul (contDiff_prop3Phi.comp
      (contDiff_const.mul (contDiff_prop3Psi 2))))).contDiffOn.congr hf_eq
  · exact (contDiff_prop3Phi.comp (((contDiff_prop3Psi 2).comp
      ((contDiff_id.sub contDiff_const).div_const d)).div_const 2)).contDiffOn

/-- `prop3H` is piecewise $C^2$ full-branch on $[0, 1]$ for `prop3HPartition`. -/
theorem isPiecewiseC2FullBranchWith_prop3H :
    IsPiecewiseC2FullBranchWith prop3H (Icc 0 1) prop3HPartition := by
  have hq3_eq : prop3Phi (3 / 4) = 1 - prop3Phi (1 / 4) := by
    rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, prop3Phi_one_sub]
  have hd0 : IsDiffeomorphOn 2 prop3H (Ioo 0 (prop3Phi (1 / 4))) (Ioo 0 1) := by
    refine isDiffeomorphOn_affinePhi2Psi (Ioo 0 (prop3Phi (1 / 4))) (b := 1) (d := -2) (by norm_num)
      (fun x hx ↦ by rw [prop3H_eq_of_Icc_q1 hx.1.le hx.2.le]; ring)
      (fun x hx ↦ by
        have hp := prop3Psi_mem_Ioo hx; rw [prop3Psi_zero, prop3Psi_prop3Phi] at hp
        have hphi : prop3Phi (2 * prop3Psi x) ∈ Ioo 0 (1 / 2) := prop3Phi_mem_Ioo
          (by rw [prop3Psi_zero]; linarith [hp.1]) (by rw [prop3Psi_half]; linarith [hp.2])
        exact ⟨by linarith [hphi.2], by linarith [hphi.1]⟩)
      (fun y hy ↦ by
        have hp := prop3Psi_mem_Ioo
          (show (y - 1) / -2 ∈ Ioo 0 (1 / 2) from ⟨by linarith [hy.2], by linarith [hy.1]⟩)
        rw [prop3Psi_zero, prop3Psi_half] at hp
        exact prop3Phi_mem_Ioo (by rw [prop3Psi_zero]; linarith [hp.1])
          (by rw [prop3Psi_prop3Phi]; linarith [hp.2]))
  have hd1 : IsDiffeomorphOn 2 prop3H (Ioo (prop3Phi (1 / 4)) (1 / 2)) (Ioo 0 1) := by
    refine isDiffeomorphOn_affinePhi2Psi (Ioo (prop3Phi (1 / 4)) (1 / 2)) (b := -1) (d := 2)
      (by norm_num)
      (fun x hx ↦ by
        have hp := prop3Psi_mem_Ioo hx; rw [prop3Psi_prop3Phi, prop3Psi_half] at hp
        have hphi : prop3Phi (2 * prop3Psi x) ∈ Ioo (1 / 2) 1 := prop3Phi_mem_Ioo
          (by rw [prop3Psi_half]; linarith [hp.1]) (by rw [prop3Psi_one]; linarith [hp.2])
        have hxI : x ∈ Icc (0 : ℝ) 1 :=
          ⟨prop3Phi_quarter_bounds.1.le.trans hx.1.le, by linarith [hx.2]⟩
        rw [prop3H_apply,
          mapXor_eq_of_isMirrorSymmetric isMirrorSymmetric_prop3MapF_prop3MapG x hxI,
          prop3MapF_apply, Dynamics.tentMap_of_le_half hp.2.le, abs_of_pos (by linarith [hphi.1])]
        ring)
      (fun x hx ↦ by
        have hp := prop3Psi_mem_Ioo hx; rw [prop3Psi_prop3Phi, prop3Psi_half] at hp
        have hphi : prop3Phi (2 * prop3Psi x) ∈ Ioo (1 / 2) 1 := prop3Phi_mem_Ioo
          (by rw [prop3Psi_half]; linarith [hp.1]) (by rw [prop3Psi_one]; linarith [hp.2])
        exact ⟨by linarith [hphi.1], by linarith [hphi.2]⟩)
      (fun y hy ↦ by
        have hp := prop3Psi_mem_Ioo
          (show (y - -1) / 2 ∈ Ioo (1 / 2) 1 from ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        rw [prop3Psi_half, prop3Psi_one] at hp
        exact prop3Phi_mem_Ioo (by rw [prop3Psi_prop3Phi]; linarith [hp.1])
          (by rw [prop3Psi_half]; linarith [hp.2]))
  rw [isPiecewiseC2FullBranchWith_iff]; intro w hw
  rw [prop3HPartition_pieces, mem_insert_iff, mem_insert_iff, mem_insert_iff,
    mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> simp_rw [interior_Icc]
  · rw [interior_Ico]; exact hd0
  · rw [interior_Ico]; exact hd1
  · rw [interior_Ico]
    exact isDiffeomorphOn_one_sub_dom prop3H_one_sub hd1
      (fun x ⟨h0, h1⟩ ↦ ⟨by linarith [hq3_eq], by linarith⟩)
      (fun x ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith [hq3_eq]⟩)
  · exact isDiffeomorphOn_one_sub_dom prop3H_one_sub hd0
      (fun x ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith [hq3_eq]⟩)
      (fun x ⟨h0, h1⟩ ↦ ⟨by linarith [hq3_eq], by linarith⟩)

/-- `prop3H` has 4 full branches on $[0, 1]$. -/
theorem hasFullBranchCount_prop3H : HasFullBranchCount prop3H (Icc 0 1) 4 :=
  hasFullBranchCount_iff.mpr ⟨prop3HPartition, prop3HPartition_finite, prop3HPartition_ncard,
    isPiecewiseC2FullBranchWith_prop3H.toIsFullBranchWith⟩

/-- `prop3H` fails `HasBoundedIterateDistortion` on `prop3HPartition` (Section 3.3). -/
theorem not_hasBoundedIterateDistortion_prop3H :
    ¬ HasBoundedIterateDistortion prop3H (Icc 0 1) prop3HPartition := by
  rw [hasBoundedIterateDistortion_iff]; rintro ⟨C, hC⟩
  let q₁ : ℝ := prop3Phi (1 / 4)
  have hq1_lo : 1 / 4 < q₁ := quarter_lt_prop3Phi_quarter
  have hH_0 : prop3H 0 = 1 := by
    rw [prop3H_eq_of_Icc_q1 le_rfl (by linarith), prop3Psi_zero, mul_zero, prop3Phi_zero]; ring
  have hH_q1 : prop3H q₁ = 0 := by
    rw [prop3H_eq_of_Icc_q1 (by linarith) le_rfl, prop3Psi_prop3Phi,
      show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num, prop3Phi_half]; norm_num
  have hH_anti : StrictAntiOn prop3H (Icc 0 q₁) := fun a ha b hb hab ↦ by
    rw [prop3H_eq_of_Icc_q1 ha.1 ha.2, prop3H_eq_of_Icc_q1 hb.1 hb.2]
    linarith [strictMono_prop3Phi (show 2 * prop3Psi a < 2 * prop3Psi b by
      linarith [strictMono_prop3Psi hab])]
  have hderiv_15 : ∀ m : ℕ, HasDerivAt (prop3H^[m]) ((-4 / 13 : ℝ) ^ m) (1 / 5) := fun m ↦ by
    have hd1 : HasDerivAt prop3H (-4 / 13 : ℝ) (1 / 5) := by
      have hm := prop3H_hasDerivAt_of_mem_Ioo (z := 1 / 5) ⟨by norm_num, by linarith [hq1_lo]⟩
      have hmf : prop3MapF (1 / 5) = 2 / 5 := by
        rw [prop3MapF_apply, Dynamics.tentMap_of_le_half (by rw [prop3Psi_apply]; norm_num),
          show 2 * prop3Psi (1 / 5) = prop3Psi (2 / 5) by
            rw [prop3Psi_apply, prop3Psi_apply]; norm_num,
          prop3Phi_prop3Psi]
      rw [hmf, deriv_prop3Psi, deriv_prop3Psi] at hm; convert hm using 1; norm_num
    induction m with
    | zero => simpa using hasDerivAt_id (1 / 5 : ℝ)
    | succ k ih =>
      have hcomp := (prop3H_iterate_one_fifth k ▸ hd1).comp (1 / 5) ih
      exact (hcomp.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ Function.iterate_succ_apply' prop3H k t)).congr_deriv
        (by rw [pow_succ'])
  have hcyl : ∀ m : ℕ, ∃ a b : ℝ, 0 < a ∧ a < 1 / 5 ∧ 1 / 5 < b ∧ b < q₁ ∧
      (∀ x ∈ Icc a b, ∀ i < m, prop3H^[i] x ∈ Ioo 0 q₁) ∧
      ((prop3H^[m] a = 1 / 8 ∧ prop3H^[m] b = 1 / 4) ∨
        (prop3H^[m] a = 1 / 4 ∧ prop3H^[m] b = 1 / 8)) := fun m ↦ by
    induction m with
    | zero => exact ⟨1 / 8, 1 / 4, by norm_num, by norm_num, by norm_num, hq1_lo,
        fun _ _ _ hi ↦ absurd hi (Nat.not_lt_zero _), Or.inl ⟨rfl, rfl⟩⟩
    | succ k ih =>
      obtain ⟨a, b, ha0, ha15, h15b, hbq, hkeep, hend⟩ := ih
      have hc : ContinuousOn prop3H (Icc 0 q₁) := continuous_prop3H.continuousOn
      have hq1_lt : q₁ < 1 := prop3Phi_quarter_bounds.2.1.trans (by norm_num)
      obtain ⟨a', ha'I, ha'_eq⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 / 5 by norm_num)
        (hc.mono (Icc_subset_Icc_right (by linarith)))
        (show b ∈ Icc (prop3H (1 / 5)) (prop3H 0) from
          ⟨by rw [prop3H_fixed_one_fifth]; linarith, by rw [hH_0]; linarith⟩)
      obtain ⟨b', hb'I, hb'_eq⟩ := intermediate_value_Icc' (show (1 / 5 : ℝ) ≤ q₁ by linarith)
        (hc.mono (Icc_subset_Icc_left (by norm_num)))
        (show a ∈ Icc (prop3H q₁) (prop3H (1 / 5)) from
          ⟨by rw [hH_q1]; linarith, by rw [prop3H_fixed_one_fifth]; linarith⟩)
      have ha'0 : 0 < a' := lt_of_le_of_ne ha'I.1 fun h ↦ by rw [← h, hH_0] at ha'_eq; linarith
      have ha'15 : a' < 1 / 5 := lt_of_le_of_ne ha'I.2 fun h ↦ by
        rw [h, prop3H_fixed_one_fifth] at ha'_eq; linarith
      have h15b' : 1 / 5 < b' := lt_of_le_of_ne hb'I.1 fun h ↦ by
        rw [← h, prop3H_fixed_one_fifth] at hb'_eq; linarith
      have hb'q : b' < q₁ := lt_of_le_of_ne hb'I.2 fun h ↦ by rw [h, hH_q1] at hb'_eq; linarith
      have hmap : ∀ x ∈ Icc a' b', prop3H x ∈ Icc a b := fun x hx ↦
        ⟨hb'_eq ▸ hH_anti.antitoneOn ⟨ha'0.le.trans hx.1, hx.2.trans hb'q.le⟩
          ⟨by linarith, hb'q.le⟩ hx.2,
         ha'_eq ▸ hH_anti.antitoneOn ⟨ha'0.le, by linarith⟩
          ⟨ha'0.le.trans hx.1, hx.2.trans hb'q.le⟩ hx.1⟩
      refine ⟨a', b', ha'0, ha'15, h15b', hb'q, fun x hx i hi ↦ ?_, ?_⟩
      · cases i with
        | zero => exact ⟨by dsimp; linarith [hx.1], by dsimp; linarith [hx.2]⟩
        | succ j =>
          rw [Function.iterate_succ_apply]
          exact hkeep (prop3H x) (hmap x hx) j (Nat.succ_lt_succ_iff.mp hi)
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ha'_eq, hb'_eq]
        exact hend.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)
  have hx_pos : (0 : ℝ) < 1 / (16 * (Real.exp C + 1)) := by positivity
  obtain ⟨n, hn_lt⟩ := exists_pow_lt_of_lt_one hx_pos (by norm_num : (4 / 13 : ℝ) < 1)
  have hn1 : 1 ≤ n := by
    by_contra! h0; have hn0 : n = 0 := by omega
    rw [hn0, pow_zero] at hn_lt
    have : 1 / (16 * (Real.exp C + 1)) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Real.exp_pos C]) (by positivity)
    linarith
  obtain ⟨a, b, ha0, ha15, h15b, hbq, hkeep, hend⟩ := hcyl n
  let wp : Fin n → Set ℝ := fun _ ↦ Ico 0 q₁
  have hwp : ∀ i, wp i ∈ prop3HPartition.pieces := fun _ ↦ by
    rw [prop3HPartition_pieces]; exact mem_insert _ _
  have hsub_int : Ioo a b ⊆ interior (iteratedPartitionPiece prop3H n wp) :=
    interior_maximal (fun z hz ↦ mem_iteratedPartitionPiece_iff.mpr fun i ↦
      ⟨(hkeep z (Ioo_subset_Icc_self hz) i i.isLt).1.le,
       (hkeep z (Ioo_subset_Icc_self hz) i i.isLt).2⟩) isOpen_Ioo
  have hcont_n := continuous_prop3H.iterate n
  obtain ⟨δa, hδa, hca⟩ := Metric.continuousAt_iff.mp
    (hcont_n.continuousAt (x := a)) (1 / 32) (by norm_num)
  obtain ⟨δb, hδb, hcb⟩ := Metric.continuousAt_iff.mp
    (hcont_n.continuousAt (x := b)) (1 / 32) (by norm_num)
  let a' : ℝ := min ((a + 1 / 5) / 2) (a + δa / 2)
  let b' : ℝ := max ((1 / 5 + b) / 2) (b - δb / 2)
  have ha'_mem : a' ∈ Ioo a (1 / 5) :=
    ⟨lt_min (by linarith) (by linarith), min_lt_of_left_lt (by linarith)⟩
  have hb'_mem : b' ∈ Ioo (1 / 5) b :=
    ⟨lt_max_iff.mpr (Or.inl (by linarith)), max_lt (by linarith) (by linarith)⟩
  have ha'b' : a' < b' := by linarith [ha'_mem.2, hb'_mem.1]
  have hdiff_on : ∀ z ∈ Icc a' b', DifferentiableAt ℝ (prop3H^[n]) z := fun z hz ↦ by
    have horb := hkeep z ⟨by linarith [ha'_mem.1, hz.1], by linarith [hb'_mem.2, hz.2]⟩
    have hstep : ∀ k ≤ n, DifferentiableAt ℝ (prop3H^[k]) z := fun k hk ↦ by
      induction k with
      | zero => exact differentiableAt_id
      | succ j ih =>
        have hfn := (prop3H_hasDerivAt_of_mem_Ioo (horb j hk)).differentiableAt
        exact (hfn.comp z (ih (Nat.le_of_lt hk))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ Function.iterate_succ_apply' prop3H j t)
    exact hstep n le_rfl
  obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope (prop3H^[n]) (deriv (prop3H^[n]))
    ha'b' hcont_n.continuousOn fun z hz ↦ (hdiff_on z (Ioo_subset_Icc_self hz)).hasDerivAt
  have h_gap : (1 / 16 : ℝ) ≤ |prop3H^[n] b' - prop3H^[n] a'| := by
    have hda : |prop3H^[n] a' - prop3H^[n] a| < 1 / 32 := hca (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ha'_mem.1], by linarith [min_le_right ((a + 1 / 5) / 2) (a + δa / 2)]⟩)
    have hdb : |prop3H^[n] b' - prop3H^[n] b| < 1 / 32 := hcb (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right ((1 / 5 + b) / 2) (b - δb / 2)], by linarith [hb'_mem.2]⟩)
    have hba : |prop3H^[n] b - prop3H^[n] a| = 1 / 8 := by
      rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num
    have h1 := abs_sub_le (prop3H^[n] b) (prop3H^[n] b') (prop3H^[n] a')
    have h3 := abs_sub_le (prop3H^[n] b) (prop3H^[n] a') (prop3H^[n] a)
    rw [abs_sub_comm (prop3H^[n] b) (prop3H^[n] b')] at h1; linarith
  have hderiv_ξ : (1 / 16 : ℝ) ≤ |deriv (prop3H^[n]) ξ| := by
    have hba_lt : b' - a' < 1 := by
      have : q₁ < 1 := prop3Phi_quarter_bounds.2.1.trans (by norm_num)
      linarith [ha0, ha'_mem.1, hb'_mem.2, hbq]
    rw [hξ_slope, abs_div, abs_of_pos (sub_pos.mpr ha'b'), le_div_iff₀ (sub_pos.mpr ha'b')]
    nlinarith
  obtain ⟨_, _, _, _, hlog⟩ := hC n hn1 wp hwp ξ
    (hsub_int ⟨by linarith [ha'_mem.1, hξ_mem.1], by linarith [hb'_mem.2, hξ_mem.2]⟩)
    (1 / 5) (hsub_int ⟨ha15, h15b⟩)
  rw [(hderiv_15 n).deriv, abs_div, abs_pow, show |(-4 / 13 : ℝ)| = 4 / 13 by norm_num] at hlog
  have hrat_gt : Real.exp C < |deriv (prop3H^[n]) ξ| / (4 / 13 : ℝ) ^ n := by
    rw [lt_div_iff₀ (by positivity)]
    have h1 := mul_lt_mul' (by linarith : Real.exp C ≤ Real.exp C + 1) hn_lt (by positivity)
      (by linarith [Real.exp_pos C])
    have h2 : (Real.exp C + 1) * (1 / (16 * (Real.exp C + 1))) = 1 / 16 := by
      have hne : Real.exp C + 1 ≠ 0 := by linarith [Real.exp_pos C]
      field_simp [hne]
    linarith
  have hlog_gt : C < Real.log (|deriv (prop3H^[n]) ξ| / (4 / 13 : ℝ) ^ n) := by
    rw [← Real.log_exp C]; exact Real.log_lt_log (Real.exp_pos C) hrat_gt
  linarith

/-- **Strengthened Refutation of Proposition 9 (Section 3.3)**. -/
theorem refute_prop3_strengthened :
    ∃ f g : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ ContinuousOn g (Icc 0 1) ∧
      MapsTo f (Icc 0 1) (Icc 0 1) ∧ MapsTo g (Icc 0 1) (Icc 0 1) ∧
      IsMirrorSymmetric f g (Icc 0 1) ∧
      (∃ P : IntervalPartition (Icc 0 1), P.pieces.Finite ∧ P.pieces.ncard = 2 ∧
        IsPiecewiseC2FullBranchWith f (Icc 0 1) P ∧
        IsPiecewiseC2FullBranchWith g (Icc 0 1) P ∧
        HasBoundedIterateDistortion f (Icc 0 1) P ∧
        HasBoundedIterateDistortion g (Icc 0 1) P) ∧
      Dynamics.IsMetricDevaneyChaoticOn f (Icc 0 1) ∧
      Dynamics.IsMetricDevaneyChaoticOn g (Icc 0 1) ∧
      ¬ Dynamics.IsMetricDevaneyChaoticOn (mapXor f g) (Icc 0 1) ∧
      (∀ hH : MapsTo (mapXor f g) (Icc 0 1) (Icc 0 1),
        ¬ Dynamics.IsTopologicallyTransitive (hH.restrict (mapXor f g) (Icc 0 1) (Icc 0 1)) ∧
        ¬ IsPositiveTransitive (hH.restrict (mapXor f g) (Icc 0 1) (Icc 0 1)) ∧
        ¬ IsPointwiseSensitive (hH.restrict (mapXor f g) (Icc 0 1) (Icc 0 1)) ∧
        ¬ Dynamics.IsPositivelyExpansive (hH.restrict (mapXor f g) (Icc 0 1) (Icc 0 1))) ∧
      (∃ Q : IntervalPartition (Icc 0 1), Q.pieces.Finite ∧ Q.pieces.ncard = 4 ∧
        IsPiecewiseC2FullBranchWith (mapXor f g) (Icc 0 1) Q ∧
        ¬ HasBoundedIterateDistortion (mapXor f g) (Icc 0 1) Q) :=
  ⟨prop3MapF, prop3MapG, continuous_prop3MapF.continuousOn, continuous_prop3MapG.continuousOn,
    mapsTo_prop3MapF_unitIcc, mapsTo_prop3MapG_unitIcc, isMirrorSymmetric_prop3MapF_prop3MapG,
    ⟨halfSplitPartition, halfSplitPartition_finite, halfSplitPartition_ncard,
      isPiecewiseC2FullBranchWith_prop3MapF, isPiecewiseC2FullBranchWith_prop3MapG,
      hasBoundedIterateDistortion_prop3MapF, hasBoundedIterateDistortion_prop3MapG⟩,
    isMetricDevaneyChaoticOn_prop3MapF, isMetricDevaneyChaoticOn_prop3MapG,
    not_isMetricDevaneyChaoticOn_prop3H_Icc,
    fun hH ↦ ⟨not_isTopologicallyTransitive_prop3H_Icc hH, not_isPositiveTransitive_prop3H_Icc hH,
      not_isPointwiseSensitive_prop3H_Icc hH, not_isPositivelyExpansive_prop3H_Icc hH⟩,
    ⟨prop3HPartition, prop3HPartition_finite, prop3HPartition_ncard,
      isPiecewiseC2FullBranchWith_prop3H, not_hasBoundedIterateDistortion_prop3H⟩⟩

end StrengthenedRefutation

/-! ### 2. Joint non-vacuity of the standing Proposition 9 hypotheses -/

section NonVacuity

/-- `invertedTentMap` is metric Devaney chaotic on $[0, 1]$. -/
theorem isMetricDevaneyChaoticOn_invertedTentMap :
    Dynamics.IsMetricDevaneyChaoticOn invertedTentMap (Icc 0 1) := by
  have he : unitReflectEquiv.IsTopologicalConjugacy
      (mapsTo_invertedTentMap_unitIcc.restrict invertedTentMap (Icc 0 1) (Icc 0 1))
      (Dynamics.mapsTo_tentMap_Icc.restrict Dynamics.tentMap (Icc 0 1) (Icc 0 1)) := by
    rw [Homeomorph.isTopologicalConjugacy_iff]; intro x; ext
    simp only [Set.MapsTo.val_restrict_apply, coe_unitReflectEquiv_apply]
    rw [invertedTentMap_eq_one_sub_tentMap, sub_sub_cancel, Dynamics.tentMap_one_sub]
  exact (Dynamics.isMetricDevaneyChaoticOn_iff_of_isTopologicalConjugacy _ _ he).mpr
    Dynamics.isMetricDevaneyChaoticOn_tentMap_Icc

/-- `mapXor Dynamics.tentMap invertedTentMap` is metric Devaney chaotic on $[0, 1]$. -/
theorem isMetricDevaneyChaoticOn_mapXor_tent_invertedTent :
    Dynamics.IsMetricDevaneyChaoticOn (mapXor Dynamics.tentMap invertedTentMap) (Icc 0 1) := by
  let H₀ : ℝ → ℝ := mapXor Dynamics.tentMap invertedTentMap
  have hmaps : MapsTo H₀ (Icc 0 1) (Icc 0 1) :=
    mapsTo_mapXor_unitIcc Dynamics.mapsTo_tentMap_Icc mapsTo_invertedTentMap_unitIcc
  have hH₀_eq : ∀ x : ℝ, H₀ x = 1 - Dynamics.tentMap^[2] x := fun x ↦ by
    dsimp [H₀]
    rw [mapXor_eq_abs_sub, invertedTentMap_eq_one_sub_tentMap,
      show Dynamics.tentMap x - (1 - Dynamics.tentMap x) = 2 * Dynamics.tentMap x - 1 by ring,
      ← invertedTentMap_apply, invertedTentMap_eq_one_sub_tentMap]; rfl
  have hch2 : Dynamics.IsMetricDevaneyChaotic (Dynamics.tentMapIcc^[2]) := by
    have hinf : Infinite (Icc (0 : ℝ) 1) :=
      (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).to_subtype
    rw [Dynamics.isMetricDevaneyChaotic_iff_of_infinite]
    refine ⟨Dynamics.isMetricDevaneyChaotic_tentMapIcc.continuous.iterate 2, ?_, ?_⟩
    · rw [Dynamics.isTopologicallyTransitive_iff_preimage]
      intro U V hUo hUne _ ⟨v, hv⟩
      obtain ⟨N, hN⟩ := Dynamics.exists_tentMapIcc_iterate_image_eq_univ hUo hUne
      have hv_mem : v ∈ (Dynamics.tentMapIcc^[2 * N]) '' U := by
        rw [hN (2 * N) (by omega)]; exact mem_univ v
      obtain ⟨u, huU, hu_eq⟩ := hv_mem
      refine ⟨N, u, huU, ?_⟩
      simpa only [mem_preimage, ← Function.iterate_mul, hu_eq] using hv
    · refine Dynamics.isMetricDevaneyChaotic_tentMapIcc.dense_periodicPts.mono fun x hx ↦ ?_
      obtain ⟨p, hp, hpx⟩ := hx; exact ⟨p, hp, hpx.iterate 2⟩
  have he : unitReflectEquiv.IsTopologicalConjugacy
      (hmaps.restrict H₀ (Icc 0 1) (Icc 0 1)) (Dynamics.tentMapIcc^[2]) := by
    rw [Homeomorph.isTopologicalConjugacy_iff]; intro x; ext
    simp only [Set.MapsTo.val_restrict_apply, Dynamics.coe_tentMapIcc_iterate,
      coe_unitReflectEquiv_apply]
    rw [hH₀_eq, sub_sub_cancel]
    change Dynamics.tentMap (Dynamics.tentMap x.1) = Dynamics.tentMap (Dynamics.tentMap (1 - x.1))
    rw [Dynamics.tentMap_one_sub]
  rw [Dynamics.isMetricDevaneyChaoticOn_iff_of_mapsTo hmaps]
  exact he.isMetricDevaneyChaotic_iff.mpr hch2

private lemma hasDerivAt_tentMap_on_pieces (u : ℝ) (hu : u ∈ Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1) :
    ∃ c : ℝ, |c| = 2 ∧ HasDerivAt Dynamics.tentMap (c * 1 / 1) u := by
  rcases hu with hu0 | hu1
  · refine ⟨2, by norm_num, (((hasDerivAt_id u).const_mul 2).congr_deriv
      (by ring)).congr_of_eventuallyEq ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds hu0] with t ht; exact Dynamics.tentMap_of_le_half ht.2.le
  · refine ⟨-2, by norm_num, ((((hasDerivAt_id u).const_sub 1).const_mul 2).congr_deriv
      (by ring)).congr_of_eventuallyEq ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds hu1] with t ht; exact Dynamics.tentMap_of_half_le ht.1.le

/-- `Dynamics.tentMap` satisfies `HasBoundedIterateDistortion` on `halfSplitPartition`. -/
theorem hasBoundedIterateDistortion_tentMap_halfSplit :
    HasBoundedIterateDistortion Dynamics.tentMap (Icc 0 1) halfSplitPartition :=
  hasBoundedIterateDistortion_of_weightedSlope zero_lt_one (fun _ _ ↦ ⟨le_rfl, le_rfl⟩)
    Dynamics.mapsTo_tentMap_Icc Dynamics.continuous_tentMap
    (Or.inl Dynamics.strictMonoOn_tentMap_left) (Or.inr Dynamics.strictAntiOn_tentMap_right)
    hasDerivAt_tentMap_on_pieces

/-- `invertedTentMap` satisfies `HasBoundedIterateDistortion` on `halfSplitPartition`. -/
theorem hasBoundedIterateDistortion_invertedTentMap :
    HasBoundedIterateDistortion invertedTentMap (Icc 0 1) halfSplitPartition := by
  refine hasBoundedIterateDistortion_of_weightedSlope zero_lt_one (fun _ _ ↦ ⟨le_rfl, le_rfl⟩)
    mapsTo_invertedTentMap_unitIcc continuous_invertedTentMap
    (Or.inr fun _ ha _ hb hab ↦ by
      rw [invertedTentMap_eq_one_sub_tentMap, invertedTentMap_eq_one_sub_tentMap]
      linarith [Dynamics.strictMonoOn_tentMap_left ha hb hab])
    (Or.inl fun _ ha _ hb hab ↦ by
      rw [invertedTentMap_eq_one_sub_tentMap, invertedTentMap_eq_one_sub_tentMap]
      linarith [Dynamics.strictAntiOn_tentMap_right ha hb hab]) fun u hu ↦ ?_
  obtain ⟨c, hc, hd⟩ := hasDerivAt_tentMap_on_pieces u hu
  refine ⟨-c, by simpa using hc, ?_⟩
  rw [invertedTentMap_eq_mirrorMap_tentMap, mirrorMap_def]
  convert hd.const_sub 1 using 1; ring

private lemma isPiecewiseC2FullBranchWith_tentMap :
    IsPiecewiseC2FullBranchWith Dynamics.tentMap (Icc 0 1) halfSplitPartition := by
  rw [isPiecewiseC2FullBranchWith_iff]; intro w hw
  rw [halfSplitPartition_pieces, mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with rfl | rfl <;> simp_rw [interior_Icc]
  · rw [interior_Ico, isDiffeomorphOn_iff]
    refine ⟨fun y ↦ y / 2, fun x hx ↦ ⟨?_, ?_⟩, fun y hy ↦ ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Dynamics.tentMap_of_le_half hx.2.le]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [Dynamics.tentMap_of_le_half hx.2.le]; ring
    · exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · rw [Dynamics.tentMap_of_le_half (by linarith [hy.2])]; ring
    · exact (contDiff_const.mul contDiff_id).contDiffOn.congr fun x hx ↦
        Dynamics.tentMap_of_le_half hx.2.le
    · exact (contDiff_id.div_const 2).contDiffOn
  · rw [isDiffeomorphOn_iff]
    refine ⟨fun y ↦ 1 - y / 2, fun x hx ↦ ⟨?_, ?_⟩, fun y hy ↦ ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Dynamics.tentMap_of_half_le hx.1.le]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · rw [Dynamics.tentMap_of_half_le hx.1.le]; ring
    · exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    · rw [Dynamics.tentMap_of_half_le (by linarith [hy.2])]; ring
    · exact (contDiff_const.mul (contDiff_const.sub contDiff_id)).contDiffOn.congr fun x hx ↦
        Dynamics.tentMap_of_half_le hx.1.le
    · exact (contDiff_const.sub (contDiff_id.div_const 2)).contDiffOn

/-- **Non-vacuity of Proposition 9's standing hypotheses**: `(Dynamics.tentMap, invertedTentMap)`
satisfies all smoothness, full-branch, bounded-distortion, mirror-symmetry, and Devaney-chaos
hypotheses on $[0, 1]$, and its fuzzy XOR combination is Devaney chaotic on $[0, 1]$. -/
theorem prop3_hypotheses_nonvacuous :
    ∃ f g : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ ContinuousOn g (Icc 0 1) ∧
      MapsTo f (Icc 0 1) (Icc 0 1) ∧ MapsTo g (Icc 0 1) (Icc 0 1) ∧
      IsMirrorSymmetric f g (Icc 0 1) ∧
      (∃ P : IntervalPartition (Icc 0 1), P.pieces.Finite ∧ P.pieces.ncard = 2 ∧
        IsPiecewiseC2FullBranchWith f (Icc 0 1) P ∧
        IsPiecewiseC2FullBranchWith g (Icc 0 1) P ∧
        HasBoundedIterateDistortion f (Icc 0 1) P ∧
        HasBoundedIterateDistortion g (Icc 0 1) P) ∧
      Dynamics.IsMetricDevaneyChaoticOn f (Icc 0 1) ∧
      Dynamics.IsMetricDevaneyChaoticOn g (Icc 0 1) ∧
      Dynamics.IsMetricDevaneyChaoticOn (mapXor f g) (Icc 0 1) := by
  have hism : IsMirrorSymmetric Dynamics.tentMap invertedTentMap (Icc 0 1) := by
    rw [isMirrorSymmetric_iff]; intro x _; exact invertedTentMap_eq_one_sub_tentMap x
  have hc2g : IsPiecewiseC2FullBranchWith invertedTentMap (Icc 0 1) halfSplitPartition := by
    rw [invertedTentMap_eq_mirrorMap_tentMap]
    exact isPiecewiseC2FullBranchWith_mirrorMap isPiecewiseC2FullBranchWith_tentMap
  exact ⟨Dynamics.tentMap, invertedTentMap, Dynamics.continuous_tentMap.continuousOn,
    continuous_invertedTentMap.continuousOn, Dynamics.mapsTo_tentMap_Icc,
    mapsTo_invertedTentMap_unitIcc, hism,
    ⟨halfSplitPartition, halfSplitPartition_finite, halfSplitPartition_ncard,
      isPiecewiseC2FullBranchWith_tentMap, hc2g, hasBoundedIterateDistortion_tentMap_halfSplit,
      hasBoundedIterateDistortion_invertedTentMap⟩,
    Dynamics.isMetricDevaneyChaoticOn_tentMap_Icc, isMetricDevaneyChaoticOn_invertedTentMap,
    isMetricDevaneyChaoticOn_mapXor_tent_invertedTent⟩

end NonVacuity

end Papers.arxiv_2101_00053
