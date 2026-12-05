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
public import Papers.arxiv_2101_00053.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Literal Refutation of Proposition 9 and Shared Conjugacy Helpers

This module provides shared helper lemmas for piecewise $C^2$ full-branch mirror maps and
non-transitivity on invariant subintervals, and formalizes the literal $k = 1$ smooth rational
involution counterexample to Proposition 9 of Chemlal (Section 3.3) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Shared helpers**: `coe_restrict_iterate`, `not_isPositiveTransitive_of_invariant_subset`,
  `not_isTopologicallyTransitive_of_invariant_subset`,
  `IsPiecewiseC2FullBranchWith.toIsFullBranchWith`, `isPiecewiseC2FullBranchWith_mirrorMap`,
  `unitReflectEquiv`, `coe_unitReflectEquiv_apply`, `coe_unitReflectEquiv_symm_apply`.
- **Literal $k = 1$ counterexample**: `involutionWitness`, `unitPartition`,
  `isPiecewiseC2FullBranchWith_involutionWitness`,
  `isPiecewiseC2FullBranchWith_mirror_involutionWitness`,
  `hasBoundedDerivDistortion_involutionWitness`,
  `hasBoundedDerivDistortion_mirror_involutionWitness`,
  `hasBoundedIterateDistortion_involutionWitness`, `mapsTo_mapXor_involutionWitness_half_one`,
  `not_isPositiveTransitive_prop3LiteralH`, `not_isMetricDevaneyChaoticOn_prop3LiteralH`,
  `refute_prop3_literal`.
-/

public section

namespace Papers.arxiv_2101_00053

open Set

section SharedHelpers

/-- Coercion of an iterate of a restricted self-map to $\mathbb{R}$ equals the iterate of the
ambient map. -/
theorem coe_restrict_iterate {f : ℝ → ℝ} {A : Set ℝ} (hf : MapsTo f A A)
    (n : ℕ) (x : A) : ((hf.restrict f A A)^[n] x : ℝ) = f^[n] x := by
  induction n with
  | zero => rfl
  | succ m ihm =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change f ↑((hf.restrict f A A)^[m] x) = f (f^[m] ↑x); rw [ihm]

/-- A self-map of $[0, 1]$ with a forward-invariant subset $K$ containing a nonempty open subset
$U_0 \subseteq [0, 1]$ and disjoint from a nonempty open subset $V_0 \subseteq [0, 1]$ is not
positively transitive on $[0, 1]$. -/
theorem not_isPositiveTransitive_of_invariant_subset {f : ℝ → ℝ}
    (hf : MapsTo f (Icc 0 1) (Icc 0 1)) {K U₀ V₀ : Set ℝ}
    (hK : MapsTo f K K) (hUK : U₀ ⊆ K) (hUI : U₀ ⊆ Icc 0 1) (hUo : IsOpen U₀)
    (hUne : U₀.Nonempty) (hVI : V₀ ⊆ Icc 0 1) (hVo : IsOpen V₀) (hVne : V₀.Nonempty)
    (hdisj : Disjoint K V₀) :
    ¬ IsPositiveTransitive (hf.restrict f (Icc 0 1) (Icc 0 1)) := by
  rw [isPositiveTransitive_iff]; intro hpos
  obtain ⟨u, hu⟩ := hUne; obtain ⟨v, hv⟩ := hVne
  obtain ⟨n, _, x, hxU, hxV⟩ := hpos (Subtype.val ⁻¹' U₀) (Subtype.val ⁻¹' V₀)
    (hUo.preimage continuous_subtype_val) ⟨⟨u, hUI hu⟩, hu⟩
    (hVo.preimage continuous_subtype_val) ⟨⟨v, hVI hv⟩, hv⟩
  exact hdisj.notMem_of_mem_left (hK.iterate n (hUK hxU))
    (by simpa [coe_restrict_iterate hf n x] using hxV)

/-- A self-map of $[0, 1]$ with a forward-invariant subset $K$ containing a nonempty open subset
$U_0 \subseteq [0, 1]$ and disjoint from a nonempty open subset $V_0 \subseteq [0, 1]$ is not
topologically transitive on $[0, 1]$. -/
theorem not_isTopologicallyTransitive_of_invariant_subset {f : ℝ → ℝ}
    (hf : MapsTo f (Icc 0 1) (Icc 0 1)) {K U₀ V₀ : Set ℝ}
    (hK : MapsTo f K K) (hUK : U₀ ⊆ K) (hUI : U₀ ⊆ Icc 0 1) (hUo : IsOpen U₀)
    (hUne : U₀.Nonempty) (hVI : V₀ ⊆ Icc 0 1) (hVo : IsOpen V₀) (hVne : V₀.Nonempty)
    (hdisj : Disjoint K V₀) :
    ¬ Dynamics.IsTopologicallyTransitive (hf.restrict f (Icc 0 1) (Icc 0 1)) := by
  rw [Dynamics.isTopologicallyTransitive_iff_preimage]; intro htr
  obtain ⟨u, hu⟩ := hUne; obtain ⟨v, hv⟩ := hVne
  obtain ⟨n, x, hxU, hxV⟩ := htr (Subtype.val ⁻¹' U₀) (Subtype.val ⁻¹' V₀)
    (hUo.preimage continuous_subtype_val) ⟨⟨u, hUI hu⟩, hu⟩
    (hVo.preimage continuous_subtype_val) ⟨⟨v, hVI hv⟩, hv⟩
  exact hdisj.notMem_of_mem_left (hK.iterate n (hUK hxU))
    (by simpa [coe_restrict_iterate hf n x] using hxV)

/-- Every piecewise $C^2$ full-branch map is full-branch. -/
theorem IsPiecewiseC2FullBranchWith.toIsFullBranchWith {f : ℝ → ℝ} {I : Set ℝ}
    {P : IntervalPartition I} (h : IsPiecewiseC2FullBranchWith f I P) :
    IsFullBranchWith f I P :=
  h.isPiecewiseC1FullBranchWith.isPiecewiseContinuousFullBranchWith.isFullBranchWith

/-- Mirror reflection `mirrorMap f` preserves `IsPiecewiseC2FullBranchWith` on $[0, 1]$. -/
theorem isPiecewiseC2FullBranchWith_mirrorMap {f : ℝ → ℝ}
    {P : IntervalPartition (Icc 0 1)} (h : IsPiecewiseC2FullBranchWith f (Icc 0 1) P) :
    IsPiecewiseC2FullBranchWith (mirrorMap f) (Icc 0 1) P := by
  rw [isPiecewiseC2FullBranchWith_iff] at h ⊢; intro w hw
  have hw' := h w hw; rw [interior_Icc, isDiffeomorphOn_iff] at hw' ⊢
  obtain ⟨g, hfg, hgf, hf, hg⟩ := hw'
  have h1s : MapsTo (fun y : ℝ ↦ 1 - y) (Ioo 0 1) (Ioo 0 1) :=
    fun _ ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩
  refine ⟨fun y ↦ g (1 - y), fun x hx ↦ ⟨?_, ?_⟩, fun y hy ↦ ⟨(hgf (1 - y) (h1s hy)).1, ?_⟩,
    ?_, hg.comp (contDiffOn_const.sub contDiffOn_id) h1s⟩
  · have hm := (hfg x hx).1; rw [mirrorMap_apply]; exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
  · dsimp only; rw [mirrorMap_apply, sub_sub_cancel]; exact (hfg x hx).2
  · dsimp only; rw [mirrorMap_apply, (hgf (1 - y) (h1s hy)).2]; ring
  · rw [mirrorMap_def]; exact contDiffOn_const.sub hf

/-- Orientation-reversing homeomorphism $x \mapsto 1 - x$ of $[0, 1]$ onto itself. -/
noncomputable def unitReflectEquiv : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 where
  toFun x := ⟨1 - x.1, by linarith [x.2.2], by linarith [x.2.1]⟩
  invFun x := ⟨1 - x.1, by linarith [x.2.2], by linarith [x.2.1]⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.sub continuous_subtype_val).subtype_mk _

/-- Coercion of `unitReflectEquiv x` to $\mathbb{R}$ equals $1 - x$. -/
@[simp, grind =]
theorem coe_unitReflectEquiv_apply (x : Icc (0 : ℝ) 1) :
    (unitReflectEquiv x : ℝ) = 1 - x.1 := by rfl

/-- Coercion of `unitReflectEquiv.symm x` to $\mathbb{R}$ equals $1 - x$. -/
@[simp, grind =]
theorem coe_unitReflectEquiv_symm_apply (x : Icc (0 : ℝ) 1) :
    (unitReflectEquiv.symm x : ℝ) = 1 - x.1 := by rfl

end SharedHelpers

/-! ### 1. Literal $k = 1$ smooth rational involution counterexample -/

section LiteralCounterexample

/-- Rational involution witness $f_1(x) = (1 - x) / (1 + 3x)$ on $[0, 1]$. -/
noncomputable def involutionWitness (x : ℝ) : ℝ :=
  (1 - x) / (1 + 3 * x)

/-- Definitional unfolding of `involutionWitness`. -/
theorem involutionWitness_def :
    involutionWitness = fun x : ℝ ↦ (1 - x) / (1 + 3 * x) := by rfl

/-- Pointwise evaluation formula for `involutionWitness`. -/
@[simp, grind =]
theorem involutionWitness_apply (x : ℝ) :
    involutionWitness x = (1 - x) / (1 + 3 * x) := by rfl

/-- `involutionWitness` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_involutionWitness_unitIcc :
    MapsTo involutionWitness (Icc 0 1) (Icc 0 1) := by
  rintro x ⟨hx0, hx1⟩; have hden : 0 < 1 + 3 * x := by linarith
  rw [involutionWitness_apply]
  exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- `involutionWitness` is continuous on $[0, 1]$. -/
theorem continuousOn_involutionWitness_unitIcc :
    ContinuousOn involutionWitness (Icc 0 1) := by
  rw [involutionWitness_def]
  exact (continuousOn_const.sub continuousOn_id).div
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun x hx ↦ by linarith [hx.1]

/-- `involutionWitness` is an involution on $[0, 1]$. -/
theorem involutionWitness_involution {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    involutionWitness (involutionWitness x) = x := by
  have h1 : 1 + 3 * x ≠ 0 := by linarith [hx.1]
  rw [involutionWitness_apply, involutionWitness_apply]
  have hn : 1 - (1 - x) / (1 + 3 * x) = 4 * x / (1 + 3 * x) := by rw [one_sub_div h1]; ring
  have hd : 1 + 3 * ((1 - x) / (1 + 3 * x)) = 4 / (1 + 3 * x) := by
    rw [mul_div_assoc', one_add_div h1]; ring
  rw [hn, hd, div_div_div_cancel_right₀ h1]; ring

/-- `involutionWitness` and `mirrorMap involutionWitness` are mirror symmetric on $[0, 1]$. -/
theorem isMirrorSymmetric_involutionWitness_mirror :
    IsMirrorSymmetric involutionWitness (mirrorMap involutionWitness) (Icc 0 1) := by
  rw [isMirrorSymmetric_iff]; intro x _; rw [mirrorMap_apply]

/-- The trivial single-piece interval partition `{Set.Icc 0 1}` of $[0, 1]$. -/
def unitPartition : IntervalPartition (Icc (0 : ℝ) 1) where
  pieces := {Icc (0 : ℝ) 1}
  countable := countable_singleton _
  nonempty _ hw := hw ▸ ⟨0, left_mem_Icc.mpr zero_le_one⟩
  ordConnected _ hw := hw ▸ ordConnected_Icc
  subset _ hw := hw ▸ Subset.rfl
  pairwiseDisjoint := pairwiseDisjoint_singleton _ _
  sUnion_eq := sUnion_singleton _

/-- Definitional unfolding of `unitPartition`. -/
theorem unitPartition_def : unitPartition.pieces = {Icc (0 : ℝ) 1} := by rfl

/-- Piece membership characterization for `unitPartition`. -/
@[simp, grind =]
theorem unitPartition_pieces : unitPartition.pieces = {Icc (0 : ℝ) 1} := by rfl

/-- `involutionWitness` is piecewise $C^2$ full-branch on $[0, 1]$ for `unitPartition`. -/
theorem isPiecewiseC2FullBranchWith_involutionWitness :
    IsPiecewiseC2FullBranchWith involutionWitness (Icc 0 1) unitPartition := by
  rw [isPiecewiseC2FullBranchWith_iff]; intro w hw
  rw [unitPartition_pieces, mem_singleton_iff] at hw; subst hw
  rw [interior_Icc, isDiffeomorphOn_iff]
  have hcd : ContDiffOn ℝ 2 involutionWitness (Ioo 0 1) := by
    rw [involutionWitness_def]
    exact (contDiffOn_const.sub contDiffOn_id).div
      (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)) fun x hx ↦ by linarith [hx.1]
  have hm : MapsTo involutionWitness (Ioo 0 1) (Ioo 0 1) := fun x ⟨hx0, hx1⟩ ↦ by
    have hden : 0 < 1 + 3 * x := by linarith
    rw [involutionWitness_apply]
    exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩
  exact ⟨involutionWitness,
    fun x hx ↦ ⟨hm hx, involutionWitness_involution (Ioo_subset_Icc_self hx)⟩,
    fun y hy ↦ ⟨hm hy, involutionWitness_involution (Ioo_subset_Icc_self hy)⟩, hcd, hcd⟩

/-- `mirrorMap involutionWitness` is piecewise $C^2$ full-branch for `unitPartition`. -/
theorem isPiecewiseC2FullBranchWith_mirror_involutionWitness :
    IsPiecewiseC2FullBranchWith (mirrorMap involutionWitness) (Icc 0 1) unitPartition :=
  isPiecewiseC2FullBranchWith_mirrorMap isPiecewiseC2FullBranchWith_involutionWitness

private lemma hasDerivAt_involutionWitness {x : ℝ} (hx : -1 / 3 < x) :
    HasDerivAt involutionWitness (-4 / (1 + 3 * x) ^ 2) x := by
  rw [involutionWitness_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 + 3 * t) 3 x := by
    simpa using ((hasDerivAt_id x).const_mul 3).const_add 1
  convert h1.div h2 (by linarith) using 1; ring

private lemma interior_iteratedPartitionPiece_unit {f : ℝ → ℝ}
    (hf : MapsTo f (Icc 0 1) (Icc 0 1)) {n : ℕ} (hn : 1 ≤ n)
    {w : Fin n → Set ℝ} (hw : ∀ i, w i ∈ unitPartition.pieces) :
    interior (iteratedPartitionPiece f n w) = Ioo 0 1 := by
  have heq : iteratedPartitionPiece f n w = Icc (0 : ℝ) 1 := by
    ext x; rw [mem_iteratedPartitionPiece_iff]
    refine ⟨fun hx ↦ ?_, fun hx i ↦ ?_⟩
    · have hw0 : w ⟨0, hn⟩ = Icc 0 1 := by simpa [unitPartition_pieces] using hw ⟨0, hn⟩
      simpa [hw0] using hx ⟨0, hn⟩
    · have hw_i : w i = Icc 0 1 := by simpa [unitPartition_pieces] using hw i
      rw [hw_i]; exact hf.iterate i.val hx
  rw [heq, interior_Icc]

private lemma log_ratio_pow_le_64 {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : k ≤ 3) : Real.log (((1 + 3 * y) / (1 + 3 * x)) ^ k) ≤ Real.log 64 := by
  have hpx : 0 < 1 + 3 * x := by linarith [hx.1]
  have hpos : 0 < (1 + 3 * y) / (1 + 3 * x) := div_pos (by linarith [hy.1]) hpx
  have hle : (1 + 3 * y) / (1 + 3 * x) ≤ 4 := (div_le_iff₀ hpx).mpr (by linarith [hx.1, hy.2])
  exact Real.log_le_log (pow_pos hpos k) ((pow_le_pow_left₀ hpos.le hle k).trans
    ((pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num)))

/-- `involutionWitness` satisfies literal $n \in \{1, 2\}$ bounded derivative distortion. -/
theorem hasBoundedDerivDistortion_involutionWitness :
    HasBoundedDerivDistortion involutionWitness (Icc 0 1) unitPartition := by
  rw [hasBoundedDerivDistortion_iff]; refine ⟨Real.log 64, fun n hn w hw x hx y hy ↦ ?_⟩
  have hn1 : 1 ≤ n := by rcases hn with rfl | rfl <;> norm_num
  rw [interior_iteratedPartitionPiece_unit mapsTo_involutionWitness_unitIcc hn1 hw] at hx hy
  have hdx : 1 + 3 * x ≠ 0 := by linarith [hx.1]
  have hdy : 1 + 3 * y ≠ 0 := by linarith [hy.1]
  have hd1 : ∀ z ∈ Ioo (0 : ℝ) 1,
      iteratedDeriv 1 involutionWitness z = -4 / (1 + 3 * z) ^ 2 := fun z hz ↦ by
    rw [iteratedDeriv_one]; exact (hasDerivAt_involutionWitness (by linarith [hz.1])).deriv
  have hd2 : ∀ z ∈ Ioo (0 : ℝ) 1,
      iteratedDeriv 2 involutionWitness z = 24 / (1 + 3 * z) ^ 3 := fun z hz ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv involutionWitness =ᶠ[nhds z] fun t ↦ -4 / (1 + 3 * t) ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds (show -1 / 3 < z by linarith [hz.1])] with t ht
      exact (hasDerivAt_involutionWitness ht).deriv
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + 3 * t) 3 z := by
      simpa using ((hasDerivAt_id z).const_mul 3).const_add 1
    have hz1 : 1 + 3 * z ≠ 0 := by linarith [hz.1]
    have hdrv : HasDerivAt (fun t ↦ -4 / (1 + 3 * t) ^ 2) (24 / (1 + 3 * z) ^ 3) z := by
      convert (hasDerivAt_const z (-4 : ℝ)).div (hlin.fun_pow 2)
        (pow_ne_zero 2 hz1) using 1
      field_simp [hz1]; ring
    rw [hev.deriv_eq]; exact hdrv.deriv
  rcases hn with rfl | rfl
  · rw [hd1 x hx, hd1 y hy]
    refine ⟨div_ne_zero (by norm_num) (pow_ne_zero 2 hdx),
      div_ne_zero (by norm_num) (pow_ne_zero 2 hdy), ?_⟩
    have heq : (-4 / (1 + 3 * x) ^ 2) / (-4 / (1 + 3 * y) ^ 2) =
        ((1 + 3 * y) / (1 + 3 * x)) ^ 2 := by field_simp
    rw [heq, abs_of_nonneg (sq_nonneg _)]; exact log_ratio_pow_le_64 hx hy (by norm_num)
  · rw [hd2 x hx, hd2 y hy]
    refine ⟨div_ne_zero (by norm_num) (pow_ne_zero 3 hdx),
      div_ne_zero (by norm_num) (pow_ne_zero 3 hdy), ?_⟩
    have heq : (24 / (1 + 3 * x) ^ 3) / (24 / (1 + 3 * y) ^ 3) =
        ((1 + 3 * y) / (1 + 3 * x)) ^ 3 := by field_simp
    rw [heq, abs_of_nonneg (pow_nonneg (div_nonneg (by linarith [hy.1]) (by linarith [hx.1])) 3)]
    exact log_ratio_pow_le_64 hx hy (by norm_num)

/-- `mirrorMap involutionWitness` satisfies literal $n \in \{1, 2\}$ derivative distortion. -/
theorem hasBoundedDerivDistortion_mirror_involutionWitness :
    HasBoundedDerivDistortion (mirrorMap involutionWitness) (Icc 0 1) unitPartition := by
  obtain ⟨C, hC⟩ := hasBoundedDerivDistortion_iff.mp hasBoundedDerivDistortion_involutionWitness
  rw [hasBoundedDerivDistortion_iff]; refine ⟨C, fun n hn w hw x hx y hy ↦ ?_⟩
  have hn1 : 1 ≤ n := by rcases hn with rfl | rfl <;> norm_num
  have hI1 := interior_iteratedPartitionPiece_unit
    (mapsTo_mirrorMap_unitIcc mapsTo_involutionWitness_unitIcc) hn1 hw
  have hI2 := interior_iteratedPartitionPiece_unit mapsTo_involutionWitness_unitIcc hn1 hw
  obtain ⟨h1, h2, h3⟩ := hC n hn w hw x (hI2 ▸ hI1 ▸ hx) y (hI2 ▸ hI1 ▸ hy)
  have hm : mirrorMap involutionWitness = fun t ↦ (1 : ℝ) - involutionWitness t := mirrorMap_def _
  simp_rw [hm, iteratedDeriv_const_sub hn1 (1 : ℝ), iteratedDeriv_neg]
  exact ⟨neg_ne_zero.mpr h1, neg_ne_zero.mpr h2, by simpa only [neg_div_neg_eq] using h3⟩

/-- `involutionWitness` satisfies `HasBoundedIterateDistortion` for all $n \ge 1$. -/
theorem hasBoundedIterateDistortion_involutionWitness :
    HasBoundedIterateDistortion involutionWitness (Icc 0 1) unitPartition := by
  rw [hasBoundedIterateDistortion_iff]; refine ⟨Real.log 64, fun n hn w hw x hx y hy ↦ ?_⟩
  rw [interior_iteratedPartitionPiece_unit mapsTo_involutionWitness_unitIcc hn hw] at hx hy
  have hiter : ∀ k : ℕ, ∀ z ∈ Icc (0 : ℝ) 1, involutionWitness^[2 * k] z = z := fun k z hz ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, Function.iterate_add_apply,
        Function.iterate_succ_apply', Function.iterate_one, involutionWitness_involution hz, ih]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hd : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt (involutionWitness^[2 * k]) 1 z := fun z hz ↦
      (hasDerivAt_id z).congr_of_eventuallyEq
        (by filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
            exact hiter k t (Ioo_subset_Icc_self ht))
    refine ⟨(hd x hx).differentiableAt, by rw [(hd x hx).deriv]; norm_num,
      (hd y hy).differentiableAt, by rw [(hd y hy).deriv]; norm_num, ?_⟩
    rw [(hd x hx).deriv, (hd y hy).deriv, div_one, abs_one, Real.log_one]
    exact Real.log_nonneg (by norm_num)
  · have hd : ∀ z ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (involutionWitness^[2 * k + 1]) (-4 / (1 + 3 * z) ^ 2) z := fun z hz ↦
      (hasDerivAt_involutionWitness (by linarith [hz.1])).congr_of_eventuallyEq
        (by filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
            rw [Function.iterate_succ_apply', hiter k t (Ioo_subset_Icc_self ht)])
    have hdx : 1 + 3 * x ≠ 0 := by linarith [hx.1]
    have hdy : 1 + 3 * y ≠ 0 := by linarith [hy.1]
    refine ⟨(hd x hx).differentiableAt,
      by rw [(hd x hx).deriv]; exact div_ne_zero (by norm_num) (pow_ne_zero 2 hdx),
      (hd y hy).differentiableAt,
      by rw [(hd y hy).deriv]; exact div_ne_zero (by norm_num) (pow_ne_zero 2 hdy), ?_⟩
    rw [(hd x hx).deriv, (hd y hy).deriv]
    have heq : (-4 / (1 + 3 * x) ^ 2) / (-4 / (1 + 3 * y) ^ 2) =
        ((1 + 3 * y) / (1 + 3 * x)) ^ 2 := by field_simp
    rw [heq, abs_of_nonneg (sq_nonneg _)]; exact log_ratio_pow_le_64 hx hy (by norm_num)

/-- `mapXor involutionWitness (mirrorMap involutionWitness)` maps $[1 / 2, 1]$ into itself. -/
theorem mapsTo_mapXor_involutionWitness_half_one :
    MapsTo (mapXor involutionWitness (mirrorMap involutionWitness))
      (Icc (1 / 2) 1) (Icc (1 / 2) 1) := by
  rintro x ⟨hx_lo, hx_hi⟩; have hden : 0 < 1 + 3 * x := by linarith
  have heq : mapXor involutionWitness (mirrorMap involutionWitness) x =
      (5 * x - 1) / (1 + 3 * x) := by
    rw [mapXor_eq_of_isMirrorSymmetric isMirrorSymmetric_involutionWitness_mirror x
      ⟨by linarith, hx_hi⟩, involutionWitness_apply,
      abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hden).mpr (by linarith)))]
    field_simp; ring
  rw [heq]; exact ⟨(le_div_iff₀ hden).mpr (by linarith), (div_le_one hden).mpr (by linarith)⟩

/-- `mapXor involutionWitness (mirrorMap involutionWitness)` is not positively transitive on
$[0, 1]$. -/
theorem not_isPositiveTransitive_prop3LiteralH
    (hH : MapsTo (mapXor involutionWitness (mirrorMap involutionWitness)) (Icc 0 1) (Icc 0 1)) :
    ¬ IsPositiveTransitive (hH.restrict _ (Icc 0 1) (Icc 0 1)) :=
  not_isPositiveTransitive_of_invariant_subset hH mapsTo_mapXor_involutionWitness_half_one
    (Ioo_subset_Icc_self : Ioo (1 / 2 : ℝ) 1 ⊆ Icc (1 / 2) 1)
    (fun _ ⟨h0, h1⟩ ↦ ⟨by linarith, h1.le⟩) isOpen_Ioo ⟨3 / 4, by norm_num⟩
    (V₀ := Ioo (0 : ℝ) (1 / 2)) (fun _ ⟨h0, h1⟩ ↦ ⟨h0.le, by linarith⟩) isOpen_Ioo
    ⟨1 / 4, by norm_num⟩ (disjoint_left.mpr fun _ hxK hxV ↦ not_lt_of_ge hxK.1 hxV.2)

/-- `mapXor involutionWitness (mirrorMap involutionWitness)` is not Devaney chaotic on $[0, 1]$. -/
theorem not_isMetricDevaneyChaoticOn_prop3LiteralH :
    ¬ Dynamics.IsMetricDevaneyChaoticOn
      (mapXor involutionWitness (mirrorMap involutionWitness)) (Icc 0 1) := by
  rintro ⟨hH, hch⟩
  exact not_isTopologicallyTransitive_of_invariant_subset hH
    mapsTo_mapXor_involutionWitness_half_one
    (Ioo_subset_Icc_self : Ioo (1 / 2 : ℝ) 1 ⊆ Icc (1 / 2) 1)
    (fun _ ⟨h0, h1⟩ ↦ ⟨by linarith, h1.le⟩) isOpen_Ioo ⟨3 / 4, by norm_num⟩
    (V₀ := Ioo (0 : ℝ) (1 / 2)) (fun _ ⟨h0, h1⟩ ↦ ⟨h0.le, by linarith⟩) isOpen_Ioo
    ⟨1 / 4, by norm_num⟩ (disjoint_left.mpr fun _ hxK hxV ↦ not_lt_of_ge hxK.1 hxV.2)
    hch.isTopologicallyTransitive

/-- **Literal Refutation of Proposition 9 (Section 3.3)**. -/
theorem refute_prop3_literal :
    ∃ f g : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ ContinuousOn g (Icc 0 1) ∧
      MapsTo f (Icc 0 1) (Icc 0 1) ∧ MapsTo g (Icc 0 1) (Icc 0 1) ∧
      IsMirrorSymmetric f g (Icc 0 1) ∧
      (∃ P : IntervalPartition (Icc 0 1),
        IsPiecewiseC2FullBranchWith f (Icc 0 1) P ∧
        IsPiecewiseC2FullBranchWith g (Icc 0 1) P ∧
        HasBoundedDerivDistortion f (Icc 0 1) P ∧
        HasBoundedDerivDistortion g (Icc 0 1) P) ∧
      ¬ Dynamics.IsMetricDevaneyChaoticOn (mapXor f g) (Icc 0 1) ∧
      ∀ hH : MapsTo (mapXor f g) (Icc 0 1) (Icc 0 1),
        ¬ IsPositiveTransitive (hH.restrict (mapXor f g) (Icc 0 1) (Icc 0 1)) :=
  ⟨involutionWitness, mirrorMap involutionWitness, continuousOn_involutionWitness_unitIcc,
    continuousOn_mirrorMap continuousOn_involutionWitness_unitIcc,
    mapsTo_involutionWitness_unitIcc, mapsTo_mirrorMap_unitIcc mapsTo_involutionWitness_unitIcc,
    isMirrorSymmetric_involutionWitness_mirror,
    ⟨unitPartition, isPiecewiseC2FullBranchWith_involutionWitness,
      isPiecewiseC2FullBranchWith_mirror_involutionWitness,
      hasBoundedDerivDistortion_involutionWitness,
      hasBoundedDerivDistortion_mirror_involutionWitness⟩,
    not_isMetricDevaneyChaoticOn_prop3LiteralH, not_isPositiveTransitive_prop3LiteralH⟩

end LiteralCounterexample

end Papers.arxiv_2101_00053
