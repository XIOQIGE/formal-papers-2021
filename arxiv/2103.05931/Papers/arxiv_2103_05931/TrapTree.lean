module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05931.GeodesicInfra
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Topology.MetricSpace.Intrinsic.Basic

/-!
# Abstract Trapezoid-Tree Regions, Funnel Right-Triangle Bound, and Balanced Vertical Cutting

This module abstracts a finite tree of closed vertical trapezoids sharing vertical portals (such as
the vertical decomposition of a simple polygon or any clean tree piece of a polygonal domain) into
`TrapTreeRegion`, and proves three core theorems uniformly:

1. **Geodesic structure & convex-separator preservation (`TrapTreeRegion.exists_geodesicCurve`,
   `geodesicDist_eq_of_convex_separator`)**: every `TrapTreeRegion` is a compact geodesic domain,
   and cutting it along any convex vertical chord preserves geodesic distances on each side.
2. **Funnel right-triangle inequality (`TrapTreeRegion.funnel_right_triangle_bound`)**: for any
   vertical chord `ℓ` inside any trapezoid of `R`, any point `p ∈ R.region`, any geodesic
   projection `p_ℓ` of `p` onto `ℓ`, and any `r ∈ ℓ`,
   `3 * geodesicDist R.region p p_ℓ + dist p_ℓ.1 r.1 ≤ √10 * geodesicDist R.region p r`.
3. **Balanced vertical chord cutting (`TrapTreeRegion.bose_balanced_vertical_chord`)**: for any
   finite point set `S` of size `≥ 2` in `R.region`, there exists a vertical chord `ℓ` splitting
   `R` into at most `3` geodesically convex child `TrapTreeRegion`s whose strict parts `R_i \ ℓ`
   are pairwise disjoint, separated by `ℓ`, and each contain at most `2 * S.card / 3` points of `S`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2103_05931

/-! ### 1. Closed Vertical Trapezoids -/

section ClosedVertTrap

/-- A closed vertical trapezoid `{z : ℂ | xL ≤ z.re ≤ xR ∧ yBot z.re ≤ z.im ≤ yTop z.re}` bounded
above and below by affine functions `yBot, yTop`. -/
structure ClosedVertTrap where
  /-- Left x-coordinate of the vertical trapezoid. -/
  xL : ℝ
  /-- Right x-coordinate of the vertical trapezoid. -/
  xR : ℝ
  hx : xL < xR
  /-- Bottom bounding affine function. -/
  yBot : ℝ → ℝ
  /-- Top bounding affine function. -/
  yTop : ℝ → ℝ
  continuous_yBot : Continuous yBot
  continuous_yTop : Continuous yTop
  yBot_aff : ∀ {a b x₁ x₂ : ℝ}, a + b = 1 → yBot (a * x₁ + b * x₂) = a * yBot x₁ + b * yBot x₂
  yTop_aff : ∀ {a b x₁ x₂ : ℝ}, a + b = 1 → yTop (a * x₁ + b * x₂) = a * yTop x₁ + b * yTop x₂
  hle : ∀ x ∈ Set.Icc xL xR, yBot x ≤ yTop x

/-- The point set of a closed vertical trapezoid in `ℂ`. -/
def ClosedVertTrap.toSet (t : ClosedVertTrap) : Set ℂ :=
  {z : ℂ | t.xL ≤ z.re ∧ z.re ≤ t.xR ∧ t.yBot z.re ≤ z.im ∧ z.im ≤ t.yTop z.re}

theorem ClosedVertTrap.mem_toSet_iff (t : ClosedVertTrap) (z : ℂ) :
    z ∈ t.toSet ↔ t.xL ≤ z.re ∧ z.re ≤ t.xR ∧ t.yBot z.re ≤ z.im ∧ z.im ≤ t.yTop z.re := by
  rfl

/-- Vertical chord `{x} × [yBot x, yTop x]` of a closed vertical trapezoid at abscissa `x`. -/
def ClosedVertTrap.chord (t : ClosedVertTrap) (x : ℝ) : Set ℂ :=
  {z : ℂ | z.re = x ∧ t.yBot x ≤ z.im ∧ z.im ≤ t.yTop x}

theorem ClosedVertTrap.mem_chord_iff (t : ClosedVertTrap) (x : ℝ) (z : ℂ) :
    z ∈ t.chord x ↔ z.re = x ∧ t.yBot x ≤ z.im ∧ z.im ≤ t.yTop x := by rfl

theorem ClosedVertTrap.chord_subset_toSet (t : ClosedVertTrap) {x : ℝ}
    (hx : x ∈ Set.Icc t.xL t.xR) : t.chord x ⊆ t.toSet := by
  rintro z ⟨hre, hb, ht⟩
  exact ⟨hre ▸ hx.1, hre ▸ hx.2, hre ▸ hb, hre ▸ ht⟩

theorem ClosedVertTrap.nonempty_chord (t : ClosedVertTrap) {x : ℝ}
    (hx : x ∈ Set.Icc t.xL t.xR) : (t.chord x).Nonempty :=
  ⟨⟨x, t.yBot x⟩, rfl, le_rfl, t.hle x hx⟩

theorem ClosedVertTrap.convex_toSet (t : ClosedVertTrap) : Convex ℝ t.toSet := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  have hre : (a • z₁ + b • z₂).re = a * z₁.re + b * z₂.re := by simp [Complex.real_smul]
  have him : (a • z₁ + b • z₂).im = a * z₁.im + b * z₂.im := by simp [Complex.real_smul]
  rw [ClosedVertTrap.mem_toSet_iff, hre, him, t.yBot_aff hab, t.yTop_aff hab]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hz₁.1 ha
    have h2 := mul_le_mul_of_nonneg_left hz₂.1 hb
    have h3 : a * t.xL + b * t.xL = t.xL := by rw [← add_mul, hab, one_mul]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hz₁.2.1 ha
    have h2 := mul_le_mul_of_nonneg_left hz₂.2.1 hb
    have h3 : a * t.xR + b * t.xR = t.xR := by rw [← add_mul, hab, one_mul]
    linarith
  · linarith [mul_le_mul_of_nonneg_left hz₁.2.2.1 ha, mul_le_mul_of_nonneg_left hz₂.2.2.1 hb]
  · linarith [mul_le_mul_of_nonneg_left hz₁.2.2.2 ha, mul_le_mul_of_nonneg_left hz₂.2.2.2 hb]

theorem ClosedVertTrap.convex_chord (t : ClosedVertTrap) (x : ℝ) : Convex ℝ (t.chord x) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  have hre : (a • z₁ + b • z₂).re = a * z₁.re + b * z₂.re := by simp [Complex.real_smul]
  have him : (a • z₁ + b • z₂).im = a * z₁.im + b * z₂.im := by simp [Complex.real_smul]
  rw [ClosedVertTrap.mem_chord_iff, hre, him, hz₁.1, hz₂.1]
  refine ⟨by rw [← add_mul, hab, one_mul], ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hz₁.2.1 ha
    have h2 := mul_le_mul_of_nonneg_left hz₂.2.1 hb
    have h3 : a * t.yBot x + b * t.yBot x = t.yBot x := by rw [← add_mul, hab, one_mul]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hz₁.2.2 ha
    have h2 := mul_le_mul_of_nonneg_left hz₂.2.2 hb
    have h3 : a * t.yTop x + b * t.yTop x = t.yTop x := by rw [← add_mul, hab, one_mul]
    linarith

theorem ClosedVertTrap.isCompact_toSet (t : ClosedVertTrap) : IsCompact t.toSet := by
  have hclosed : IsClosed t.toSet := by
    have c1 : IsClosed {z : ℂ | t.xL ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
    have c2 : IsClosed {z : ℂ | z.re ≤ t.xR} := isClosed_le Complex.continuous_re continuous_const
    have c3 : IsClosed {z : ℂ | t.yBot z.re ≤ z.im} :=
      isClosed_le (t.continuous_yBot.comp Complex.continuous_re) Complex.continuous_im
    have c4 : IsClosed {z : ℂ | z.im ≤ t.yTop z.re} :=
      isClosed_le Complex.continuous_im (t.continuous_yTop.comp Complex.continuous_re)
    convert ((c1.inter c2).inter c3).inter c4 using 1
    ext z; simp only [ClosedVertTrap.toSet, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  have hbdd : Bornology.IsBounded t.toSet := by
    obtain ⟨mB, hmB⟩ := (isCompact_Icc (a := t.xL) (b := t.xR)).exists_isMinOn
      (Set.nonempty_Icc.mpr t.hx.le) t.continuous_yBot.continuousOn
    obtain ⟨mT, hmT⟩ := (isCompact_Icc (a := t.xL) (b := t.xR)).exists_isMaxOn
      (Set.nonempty_Icc.mpr t.hx.le) t.continuous_yTop.continuousOn
    let R : ℝ := max (max |t.xL| |t.xR|) (max |t.yBot mB| |t.yTop mT|) + 1
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨2 * R, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre : |z.re| ≤ R := by
      have : |z.re| ≤ max |t.xL| |t.xR| := abs_le.mpr
        ⟨by linarith [neg_abs_le t.xL, le_max_left |t.xL| |t.xR|, hz.1],
         by linarith [le_abs_self t.xR, le_max_right |t.xL| |t.xR|, hz.2.1]⟩
      linarith [le_max_left (max |t.xL| |t.xR|) (max |t.yBot mB| |t.yTop mT|)]
    have him : |z.im| ≤ R := by
      have hb : t.yBot mB ≤ z.im := (hmB.2 ⟨hz.1, hz.2.1⟩).trans hz.2.2.1
      have ht : z.im ≤ t.yTop mT := hz.2.2.2.trans (hmT.2 ⟨hz.1, hz.2.1⟩)
      have : |z.im| ≤ max |t.yBot mB| |t.yTop mT| := abs_le.mpr
        ⟨by linarith [neg_abs_le (t.yBot mB), le_max_left |t.yBot mB| |t.yTop mT|],
         by linarith [le_abs_self (t.yTop mT), le_max_right |t.yBot mB| |t.yTop mT|]⟩
      linarith [le_max_right (max |t.xL| |t.xR|) (max |t.yBot mB| |t.yTop mT|)]
    have hnorm : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    linarith
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

theorem ClosedVertTrap.isCompact_chord (t : ClosedVertTrap) {x : ℝ}
    (hx : x ∈ Set.Icc t.xL t.xR) : IsCompact (t.chord x) := by
  have hcl : IsClosed (t.chord x) := by
    have c1 : IsClosed {z : ℂ | z.re = x} := isClosed_eq Complex.continuous_re continuous_const
    have c2 : IsClosed {z : ℂ | t.yBot x ≤ z.im} :=
      isClosed_le continuous_const Complex.continuous_im
    have c3 : IsClosed {z : ℂ | z.im ≤ t.yTop x} :=
      isClosed_le Complex.continuous_im continuous_const
    convert (c1.inter c2).inter c3 using 1
    ext z; simp only [ClosedVertTrap.chord, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  exact t.isCompact_toSet.of_isClosed_subset hcl (t.chord_subset_toSet hx)

/-- Left half of `t` cut at `xCut ∈ (t.xL, t.xR)`. -/
def ClosedVertTrap.splitLeft (t : ClosedVertTrap) (xCut : ℝ) (hL : t.xL < xCut)
    (hR : xCut < t.xR) : ClosedVertTrap where
  xL := t.xL
  xR := xCut
  hx := hL
  yBot := t.yBot
  yTop := t.yTop
  continuous_yBot := t.continuous_yBot
  continuous_yTop := t.continuous_yTop
  yBot_aff := t.yBot_aff
  yTop_aff := t.yTop_aff
  hle := fun x hx ↦ t.hle x ⟨hx.1, hx.2.trans hR.le⟩

/-- Right half of `t` cut at `xCut ∈ (t.xL, t.xR)`. -/
def ClosedVertTrap.splitRight (t : ClosedVertTrap) (xCut : ℝ) (hL : t.xL < xCut)
    (hR : xCut < t.xR) : ClosedVertTrap where
  xL := xCut
  xR := t.xR
  hx := hR
  yBot := t.yBot
  yTop := t.yTop
  continuous_yBot := t.continuous_yBot
  continuous_yTop := t.continuous_yTop
  yBot_aff := t.yBot_aff
  yTop_aff := t.yTop_aff
  hle := fun x hx ↦ t.hle x ⟨hL.le.trans hx.1, hx.2⟩

theorem ClosedVertTrap.splitLeft_xL (t : ClosedVertTrap) (xCut : ℝ) (hL : t.xL < xCut)
    (hR : xCut < t.xR) : (t.splitLeft xCut hL hR).xL = t.xL := by rfl

theorem ClosedVertTrap.splitLeft_xR (t : ClosedVertTrap) (xCut : ℝ) (hL : t.xL < xCut)
    (hR : xCut < t.xR) : (t.splitLeft xCut hL hR).xR = xCut := by rfl

theorem ClosedVertTrap.splitLeft_yBot (t : ClosedVertTrap) (xCut : ℝ) (hL : t.xL < xCut)
    (hR : xCut < t.xR) : (t.splitLeft xCut hL hR).yBot = t.yBot := by rfl

theorem ClosedVertTrap.splitLeft_yTop (t : ClosedVertTrap) (xCut : ℝ) (hL : t.xL < xCut)
    (hR : xCut < t.xR) : (t.splitLeft xCut hL hR).yTop = t.yTop := by rfl

theorem ClosedVertTrap.splitRight_xL (t : ClosedVertTrap) (xCut : ℝ) (hL : t.xL < xCut)
    (hR : xCut < t.xR) : (t.splitRight xCut hL hR).xL = xCut := by rfl

theorem ClosedVertTrap.splitRight_xR (t : ClosedVertTrap) (xCut : ℝ) (hL : t.xL < xCut)
    (hR : xCut < t.xR) : (t.splitRight xCut hL hR).xR = t.xR := by rfl

theorem ClosedVertTrap.splitRight_yBot (t : ClosedVertTrap) (xCut : ℝ) (hL : t.xL < xCut)
    (hR : xCut < t.xR) : (t.splitRight xCut hL hR).yBot = t.yBot := by rfl

theorem ClosedVertTrap.splitRight_yTop (t : ClosedVertTrap) (xCut : ℝ) (hL : t.xL < xCut)
    (hR : xCut < t.xR) : (t.splitRight xCut hL hR).yTop = t.yTop := by rfl

theorem ClosedVertTrap.splitLeft_union_splitRight (t : ClosedVertTrap) (xCut : ℝ)
    (hL : t.xL < xCut) (hR : xCut < t.xR) :
    (t.splitLeft xCut hL hR).toSet ∪ (t.splitRight xCut hL hR).toSet = t.toSet := by
  ext z
  simp only [Set.mem_union, ClosedVertTrap.mem_toSet_iff, ClosedVertTrap.splitLeft,
    ClosedVertTrap.splitRight]
  constructor
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨h1, h2.trans hR.le, h3, h4⟩
    · exact ⟨hL.le.trans h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rcases le_total z.re xCut with hle | hge
    · exact Or.inl ⟨h1, hle, h3, h4⟩
    · exact Or.inr ⟨hge, h2, h3, h4⟩

theorem ClosedVertTrap.splitLeft_inter_splitRight (t : ClosedVertTrap) (xCut : ℝ)
    (hL : t.xL < xCut) (hR : xCut < t.xR) :
    (t.splitLeft xCut hL hR).toSet ∩ (t.splitRight xCut hL hR).toSet = t.chord xCut := by
  ext z
  simp only [Set.mem_inter_iff, ClosedVertTrap.mem_toSet_iff, ClosedVertTrap.mem_chord_iff,
    ClosedVertTrap.splitLeft, ClosedVertTrap.splitRight]
  constructor
  · rintro ⟨⟨_, hle, hb, ht⟩, ⟨hge, _, _, _⟩⟩
    have hre : z.re = xCut := le_antisymm hle hge
    exact ⟨hre, hre ▸ hb, hre ▸ ht⟩
  · rintro ⟨hre, hb, ht⟩
    exact ⟨⟨hre ▸ hL.le, hre.le, hre ▸ hb, hre ▸ ht⟩,
      ⟨hre.ge, hre ▸ hR.le, hre ▸ hb, hre ▸ ht⟩⟩

end ClosedVertTrap

/-! ### 2. Convex-Separator Geodesic Preservation -/

section ConvexSeparator

/-- Inside any convex subset `C ⊆ D`, `TauCeti.intrinsicEDist` is bounded by Euclidean distance. -/
theorem intrinsicEDist_le_of_convex_sub {C D : Set ℂ} (hC : Convex ℝ C) (hCD : C ⊆ D)
    (x y : ↥D) (hx : x.1 ∈ C) (hy : y.1 ∈ C) :
    TauCeti.intrinsicEDist x y ≤ ENNReal.ofReal (dist x.1 y.1) := by
  have h1 := intrinsicEDist_le_of_lipschitz_convex (f := id) (K := 1) hC
    (fun z hz ↦ hCD hz) zero_le_one (fun z₁ _ z₂ _ ↦ by simp) hx hy x y rfl rfl
  simpa using h1

private lemma eVariationOn_Icc_le_of_lipschitz {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {a b K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, dist (γ s) (γ t) ≤ K * |t - s|) :
    eVariationOn γ (Set.Icc a b) ≤ ENNReal.ofReal (K * (b - a)) := by
  unfold eVariationOn
  refine iSup_le fun ⟨m, u, hu_mono, hu_mem⟩ ↦ ?_
  have hreal : ∑ i ∈ Finset.range m, dist (γ (u (i + 1))) (γ (u i)) ≤ K * (b - a) := by
    have hstep : ∀ i ∈ Finset.range m,
        dist (γ (u (i + 1))) (γ (u i)) ≤ K * (u (i + 1) - u i) := by
      intro i _
      have h1 := hlip (u (i + 1)) (hu_mem (i + 1)) (u i) (hu_mem i)
      have hle : u i ≤ u (i + 1) := hu_mono (Nat.le_succ i)
      have habs : |u i - u (i + 1)| = u (i + 1) - u i := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      rwa [habs] at h1
    have hsum := Finset.sum_le_sum hstep
    rw [← Finset.mul_sum, Finset.sum_range_sub u m] at hsum
    have hdiff : u m - u 0 ≤ b - a := by linarith [(hu_mem m).2, (hu_mem 0).1]
    exact hsum.trans (mul_le_mul_of_nonneg_left hdiff hK)
  calc ∑ i ∈ Finset.range m, edist (γ (u (i + 1))) (γ (u i))
      = ∑ i ∈ Finset.range m, ENNReal.ofReal (dist (γ (u (i + 1))) (γ (u i))) := by
        refine Finset.sum_congr rfl fun i _ ↦ edist_dist _ _
    _ = ENNReal.ofReal (∑ i ∈ Finset.range m, dist (γ (u (i + 1))) (γ (u i))) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg).symm
    _ ≤ ENNReal.ofReal (K * (b - a)) := ENNReal.ofReal_le_ofReal hreal

/-- Monotonicity of `TauCeti.intrinsicEDist` under subset inclusion `A ⊆ D`. -/
theorem intrinsicEDist_mono_subset {A D : Set ℂ} (hAD : A ⊆ D) (p q : ↥A) :
    TauCeti.intrinsicEDist (⟨p.1, hAD p.2⟩ : ↥D) ⟨q.1, hAD q.2⟩ ≤
      TauCeti.intrinsicEDist p q := by
  let ι : ↥A → ↥D := fun x ↦ ⟨x.1, hAD x.2⟩
  have hι_cont : Continuous ι := continuous_subtype_val.subtype_mk _
  rw [TauCeti.intrinsicEDist_eq_iInf_isCurveJoining, TauCeti.intrinsicEDist_eq_iInf_isCurveJoining]
  refine le_iInf fun γ ↦ le_iInf fun hγ ↦ ?_
  have hγ' : TauCeti.IsCurveJoining (ι ∘ γ) (ι p) (ι q) :=
    ⟨hι_cont.comp_continuousOn hγ.continuousOn,
      by simp only [Function.comp_apply, hγ.source],
      by simp only [Function.comp_apply, hγ.target]⟩
  refine iInf_le_of_le (ι ∘ γ) (iInf_le_of_le hγ' ?_)
  unfold eVariationOn
  refine iSup_le fun p' ↦ le_iSup_of_le p' (le_of_eq ?_)
  refine Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Monotonicity of `geodesicDist` under subset inclusion `A ⊆ D`. -/
theorem geodesicDist_mono_subset {A D : Set ℂ} (hAD : A ⊆ D)
    (hfinA : ∀ x y : ↥A, TauCeti.intrinsicEDist x y ≠ ⊤) (p q : ↥A) :
    geodesicDist D ⟨p.1, hAD p.2⟩ ⟨q.1, hAD q.2⟩ ≤ geodesicDist A p q := by
  rw [geodesicDist_eq_toReal, geodesicDist_eq_toReal]
  exact ENNReal.toReal_mono (hfinA p q) (intrinsicEDist_mono_subset hAD p q)

/-- **Convex-separator geodesic preservation**: if `D = A ∪ B` with `A, B` closed, `A ∩ B ⊆ L`,
`L` convex, and `L ⊆ A`, then `geodesicDist A` equals `geodesicDist D` on `A`. -/
theorem geodesicDist_eq_of_convex_separator {D A B L : Set ℂ}
    (hA : IsClosed A) (hB : IsClosed B) (hcov : A ∪ B = D) (hinter : A ∩ B ⊆ L)
    (hL_conv : Convex ℝ L) (hLA : L ⊆ A)
    (hfinA : ∀ x y : ↥A, TauCeti.intrinsicEDist x y ≠ ⊤)
    (hfinD : ∀ x y : ↥D, TauCeti.intrinsicEDist x y ≠ ⊤)
    (hgeoD : ∀ x y : ↥D, ∃ γ : ℝ → ↥D,
      γ 0 = x ∧ γ 1 = y ∧ ContinuousOn γ (Set.Icc 0 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        geodesicDist D (γ s) (γ t) = |t - s| * geodesicDist D x y) ∧
      eVariationOn γ (Set.Icc 0 1) = TauCeti.intrinsicEDist x y)
    (p q : ↥A) :
    geodesicDist A p q = geodesicDist D ⟨p.1, hcov ▸ Or.inl p.2⟩ ⟨q.1, hcov ▸ Or.inl q.2⟩ := by
  have hAD : A ⊆ D := hcov ▸ Set.subset_union_left
  refine le_antisymm ?_ (geodesicDist_mono_subset hAD hfinA p q)
  let pD : ↥D := ⟨p.1, hAD p.2⟩
  let qD : ↥D := ⟨q.1, hAD q.2⟩
  obtain ⟨γ, hγ0, hγ1, hγ_cont, hγ_spd, _⟩ := hgeoD pD qD
  set d := geodesicDist D pD qD
  have hd_nn : 0 ≤ d := geodesicDist_nonneg D pD qD
  have hγ_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (γ s).1 (γ t).1 ≤ d * |t - s| := by
    intro s hs t ht
    calc dist (γ s).1 (γ t).1
        ≤ geodesicDist D (γ s) (γ t) := dist_le_geodesicDist (hfinD (γ s) (γ t))
      _ = |t - s| * d := hγ_spd s hs t ht
      _ = d * |t - s| := mul_comm _ _
  have hseg_A : ∀ {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
      (hab : a ≤ b) (hsub : ∀ t ∈ Set.Icc a b, (γ t).1 ∈ A),
      geodesicDist A ⟨(γ a).1, hsub a ⟨le_rfl, hab⟩⟩ ⟨(γ b).1, hsub b ⟨hab, le_rfl⟩⟩ ≤
        d * (b - a) := by
    intro a b ha hb hab hsub
    classical
    let γA : ℝ → ↥A := fun t ↦
      if ht : t ∈ Set.Icc a b then ⟨(γ t).1, hsub t ht⟩ else p
    have hγA_cont : ContinuousOn γA (Set.Icc a b) := by
      have h1 : ContinuousOn (fun t ↦ (γ t).1) (Set.Icc a b) :=
        continuous_subtype_val.comp_continuousOn
          (hγ_cont.mono (Set.Icc_subset_Icc ha.1 hb.2))
      have h2 : ContinuousOn (fun t ↦ (γA t).1) (Set.Icc a b) :=
        h1.congr fun t ht ↦ by simp only [γA, ht, ↓reduceDIte]
      exact continuousOn_iff_continuous_domRestrict.mpr
        ((continuousOn_iff_continuous_domRestrict.mp h2).subtype_mk _)
    have hvar : eVariationOn γA (Set.Icc a b) ≤ ENNReal.ofReal (d * (b - a)) := by
      refine eVariationOn_Icc_le_of_lipschitz hd_nn fun s hs t ht ↦ ?_
      change dist (γA s).1 (γA t).1 ≤ d * |t - s|
      simp only [γA, hs, ht, ↓reduceDIte]
      exact hγ_lip s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩ t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
    have hle := (TauCeti.intrinsicEDist_le_eVariationOn_Icc hab hγA_cont).trans hvar
    have hγAa : γA a = ⟨(γ a).1, hsub a ⟨le_rfl, hab⟩⟩ := by
      simp only [γA, Set.left_mem_Icc.mpr hab, ↓reduceDIte]
    have hγAb : γA b = ⟨(γ b).1, hsub b ⟨hab, le_rfl⟩⟩ := by
      simp only [γA, Set.right_mem_Icc.mpr hab, ↓reduceDIte]
    rw [hγAa, hγAb] at hle
    rw [geodesicDist_eq_toReal]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (mul_nonneg hd_nn (sub_nonneg.mpr hab))] at hto
  let TB : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | (γ t).1 ∈ B}
  by_cases hTB : TB.Nonempty
  · have hTB_closed : IsClosed TB := by
      have hsub : TB = ((fun t : ↥(Set.Icc (0 : ℝ) 1) ↦ t.1) ''
          ((fun t : ↥(Set.Icc (0 : ℝ) 1) ↦ (γ t.1).1) ⁻¹' B)) := by
        ext t
        simp only [TB, Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Subtype.exists]
        exact ⟨fun ⟨ht, hB⟩ ↦ ⟨t, ht, hB, rfl⟩, fun ⟨s, hs, hB, hst⟩ ↦ hst ▸ ⟨hs, hB⟩⟩
      rw [hsub]
      have hcont_sub : Continuous (fun t : ↥(Set.Icc (0 : ℝ) 1) ↦ (γ t.1).1) :=
        continuous_subtype_val.comp (continuousOn_iff_continuous_domRestrict.mp hγ_cont)
      exact ((isCompact_iff_compactSpace.mp isCompact_Icc).isCompact_univ.of_isClosed_subset
        (hB.preimage hcont_sub) (Set.subset_univ _)).image continuous_subtype_val |>.isClosed
    have hTB_comp : IsCompact TB :=
      isCompact_Icc.of_isClosed_subset hTB_closed (fun _ ht ↦ ht.1)
    let t₁ := sInf TB
    let t₂ := sSup TB
    have ht₁_mem : t₁ ∈ TB := hTB_comp.sInf_mem hTB
    have ht₂_mem : t₂ ∈ TB := hTB_comp.sSup_mem hTB
    have ht₁₂ : t₁ ≤ t₂ := csInf_le hTB_comp.bddBelow ht₂_mem
    have hleft_A : ∀ t ∈ Set.Icc (0 : ℝ) t₁, (γ t).1 ∈ A := by
      intro t ht
      by_cases hlt : t < t₁
      · have hnotB : (γ t).1 ∉ B := fun hmem ↦
          not_lt.mpr (csInf_le hTB_comp.bddBelow ⟨⟨ht.1, ht.2.trans ht₁_mem.1.2⟩, hmem⟩) hlt
        have hD : (γ t).1 ∈ A ∪ B := hcov.symm ▸ (γ t).2
        exact hD.resolve_right hnotB
      · have hteq : t = t₁ := le_antisymm ht.2 (not_lt.mp hlt)
        rw [hteq]
        by_cases ht10 : t₁ = 0
        · rw [ht10, hγ0]; exact p.2
        · have ht1_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 (Ne.symm ht10)
          have hmem_cl : (γ t₁).1 ∈ closure A := by
            rw [Metric.mem_closure_iff]
            intro ε hε
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp
              (continuous_subtype_val.comp_continuousOn hγ_cont) t₁ ht₁_mem.1 ε hε
            let s := max 0 (t₁ - δ / 2)
            have hs_lt : s < t₁ := max_lt ht1_pos (by linarith)
            have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, hs_lt.le.trans ht₁_mem.1.2⟩
            have hs_A : (γ s).1 ∈ A := by
              have hnotB : (γ s).1 ∉ B := fun hmem ↦
                not_lt.mpr (csInf_le hTB_comp.bddBelow ⟨hs_mem, hmem⟩) hs_lt
              have hD : (γ s).1 ∈ A ∪ B := hcov.symm ▸ (γ s).2
              exact hD.resolve_right hnotB
            refine ⟨(γ s).1, hs_A, ?_⟩
            rw [dist_comm]
            apply hδ s hs_mem
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt), neg_sub]
            have : t₁ - δ / 2 ≤ s := le_max_right _ _
            linarith
          rwa [hA.closure_eq] at hmem_cl
    have hright_A : ∀ t ∈ Set.Icc t₂ 1, (γ t).1 ∈ A := by
      intro t ht
      by_cases hgt : t₂ < t
      · have hnotB : (γ t).1 ∉ B := fun hmem ↦
          not_lt.mpr (le_csSup hTB_comp.bddAbove ⟨⟨ht₂_mem.1.1.trans ht.1, ht.2⟩, hmem⟩) hgt
        have hD : (γ t).1 ∈ A ∪ B := hcov.symm ▸ (γ t).2
        exact hD.resolve_right hnotB
      · have hteq : t = t₂ := le_antisymm (not_lt.mp hgt) ht.1
        rw [hteq]
        by_cases ht21 : t₂ = 1
        · rw [ht21, hγ1]; exact q.2
        · have ht2_lt : t₂ < 1 := lt_of_le_of_ne ht₂_mem.1.2 ht21
          have hmem_cl : (γ t₂).1 ∈ closure A := by
            rw [Metric.mem_closure_iff]
            intro ε hε
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp
              (continuous_subtype_val.comp_continuousOn hγ_cont) t₂ ht₂_mem.1 ε hε
            let s := min 1 (t₂ + δ / 2)
            have hs_gt : t₂ < s := lt_min ht2_lt (by linarith)
            have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₂_mem.1.1.trans hs_gt.le, min_le_left _ _⟩
            have hs_A : (γ s).1 ∈ A := by
              have hnotB : (γ s).1 ∉ B := fun hmem ↦
                not_lt.mpr (le_csSup hTB_comp.bddAbove ⟨hs_mem, hmem⟩) hs_gt
              have hD : (γ s).1 ∈ A ∪ B := hcov.symm ▸ (γ s).2
              exact hD.resolve_right hnotB
            refine ⟨(γ s).1, hs_A, ?_⟩
            rw [dist_comm]
            apply hδ s hs_mem
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
            have : s ≤ t₂ + δ / 2 := min_le_right _ _
            linarith
          rwa [hA.closure_eq] at hmem_cl
    let x₁ : ↥A := ⟨(γ t₁).1, hleft_A t₁ ⟨ht₁_mem.1.1, le_rfl⟩⟩
    let x₂ : ↥A := ⟨(γ t₂).1, hright_A t₂ ⟨le_rfl, ht₂_mem.1.2⟩⟩
    have hx₁_L : x₁.1 ∈ L := hinter ⟨x₁.2, ht₁_mem.2⟩
    have hx₂_L : x₂.1 ∈ L := hinter ⟨x₂.2, ht₂_mem.2⟩
    have h1 : geodesicDist A p x₁ ≤ d * t₁ := by
      have hs := hseg_A (Set.left_mem_Icc.mpr zero_le_one) ht₁_mem.1 ht₁_mem.1.1 hleft_A
      have hp_eq : (⟨(γ 0).1, hleft_A 0 ⟨le_rfl, ht₁_mem.1.1⟩⟩ : ↥A) = p :=
        Subtype.ext (show (γ 0).1 = p.1 from congrArg Subtype.val hγ0)
      rw [hp_eq, sub_zero] at hs
      exact hs
    have h2 : geodesicDist A x₁ x₂ ≤ d * (t₂ - t₁) := by
      have hconv_le := intrinsicEDist_le_of_convex_sub hL_conv hLA x₁ x₂ hx₁_L hx₂_L
      have hdist_le : geodesicDist A x₁ x₂ ≤ dist x₁.1 x₂.1 := by
        rw [geodesicDist_eq_toReal]
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hconv_le
        rwa [ENNReal.toReal_ofReal dist_nonneg] at hto
      have hlip2 := hγ_lip t₁ ht₁_mem.1 t₂ ht₂_mem.1
      rw [abs_of_nonneg (sub_nonneg.mpr ht₁₂)] at hlip2
      exact hdist_le.trans hlip2
    have h3 : geodesicDist A x₂ q ≤ d * (1 - t₂) := by
      have hs := hseg_A ht₂_mem.1 (Set.right_mem_Icc.mpr zero_le_one) ht₂_mem.1.2 hright_A
      have hq_eq : (⟨(γ 1).1, hright_A 1 ⟨ht₂_mem.1.2, le_rfl⟩⟩ : ↥A) = q :=
        Subtype.ext (show (γ 1).1 = q.1 from congrArg Subtype.val hγ1)
      rw [hq_eq] at hs
      exact hs
    have htri1 := geodesicDist_triangle (hfinA p x₁) (hfinA x₁ q)
    have htri2 := geodesicDist_triangle (hfinA x₁ x₂) (hfinA x₂ q)
    linarith
  · have hall_A : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).1 ∈ A := by
      intro t ht
      have hnotB : (γ t).1 ∉ B := fun hmem ↦ hTB ⟨t, ht, hmem⟩
      have hD : (γ t).1 ∈ A ∪ B := hcov.symm ▸ (γ t).2
      exact hD.resolve_right hnotB
    have hs := hseg_A (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one) zero_le_one hall_A
    have hp_eq : (⟨(γ 0).1, hall_A 0 ⟨le_rfl, zero_le_one⟩⟩ : ↥A) = p :=
      Subtype.ext (show (γ 0).1 = p.1 from congrArg Subtype.val hγ0)
    have hq_eq : (⟨(γ 1).1, hall_A 1 ⟨zero_le_one, le_rfl⟩⟩ : ↥A) = q :=
      Subtype.ext (show (γ 1).1 = q.1 from congrArg Subtype.val hγ1)
    rw [hp_eq, hq_eq, sub_zero, mul_one] at hs
    exact hs

end ConvexSeparator

/-! ### 3. Abstract `TrapTreeRegion` -/

section TrapTreeCore

/-- Undirected simple graph induced by an asymmetric left-to-right adjacency relation whose edges
satisfy `xR u = xL v`. -/
def trapTreeGraphOf {V : Type} (trap : V → ClosedVertTrap) (rightAdj : V → V → Prop)
    (rightAdj_x : ∀ {u v}, rightAdj u v → (trap u).xR = (trap v).xL) : SimpleGraph V where
  Adj u v := rightAdj u v ∨ rightAdj v u
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | h <;> exact (trap u).hx.ne (rightAdj_x h).symm⟩

theorem trapTreeGraphOf_adj_iff {V : Type} (trap : V → ClosedVertTrap) (rightAdj : V → V → Prop)
    (rightAdj_x : ∀ {u v}, rightAdj u v → (trap u).xR = (trap v).xL) (u v : V) :
    (trapTreeGraphOf trap rightAdj rightAdj_x).Adj u v ↔ rightAdj u v ∨ rightAdj v u := by rfl

/-- A finite tree of closed vertical trapezoids whose adjacent trapezoids share vertical portals,
with connected local stars and left/right degree at most `2`. -/
structure TrapTreeRegion where
  /-- Index type of vertical trapezoids in the region. -/
  V : Type
  /-- Finiteness witness for the trapezoid index type `V`. -/
  [fintypeV : Fintype V]
  /-- Decidable equality on the trapezoid index type `V`. -/
  [decEqV : DecidableEq V]
  /-- Map assigning each vertex index its closed vertical trapezoid. -/
  trap : V → ClosedVertTrap
  /-- Directed left-to-right portal adjacency relation. -/
  rightAdj : V → V → Prop
  rightAdj_x : ∀ {u v}, rightAdj u v → (trap u).xR = (trap v).xL
  rightAdj_nonempty : ∀ {u v}, rightAdj u v →
    max ((trap u).yBot (trap u).xR) ((trap v).yBot (trap v).xL) ≤
      min ((trap u).yTop (trap u).xR) ((trap v).yTop (trap v).xL)
  isTree : (trapTreeGraphOf trap rightAdj rightAdj_x).IsTree
  leftDeg_le_two : ∀ v : V, {u : V | rightAdj u v}.ncard ≤ 2
  rightDeg_le_two : ∀ u : V, {v : V | rightAdj u v}.ncard ≤ 2
  star_preconnected : ∀ z : ℂ,
    ((trapTreeGraphOf trap rightAdj rightAdj_x).induce {v : V | z ∈ (trap v).toSet}).Preconnected

instance TrapTreeRegion.instFintypeV (R : TrapTreeRegion) : Fintype R.V := R.fintypeV

instance TrapTreeRegion.instDecidableEqV (R : TrapTreeRegion) : DecidableEq R.V := R.decEqV

/-- The underlying tree graph of a `TrapTreeRegion`. -/
def TrapTreeRegion.graph (R : TrapTreeRegion) : SimpleGraph R.V :=
  trapTreeGraphOf R.trap R.rightAdj R.rightAdj_x

theorem TrapTreeRegion.graph_eq (R : TrapTreeRegion) :
    R.graph = trapTreeGraphOf R.trap R.rightAdj R.rightAdj_x := by rfl

theorem TrapTreeRegion.isTree_graph (R : TrapTreeRegion) : R.graph.IsTree := by exact R.isTree

theorem TrapTreeRegion.star_preconnected_graph (R : TrapTreeRegion) (z : ℂ) :
    (R.graph.induce {v : R.V | z ∈ (R.trap v).toSet}).Preconnected := by
  exact R.star_preconnected z

theorem TrapTreeRegion.graph_adj_iff (R : TrapTreeRegion) (u v : R.V) :
    R.graph.Adj u v ↔ R.rightAdj u v ∨ R.rightAdj v u := by rfl

theorem TrapTreeRegion.rightAdj_asymm (R : TrapTreeRegion) {u v : R.V}
    (h : R.rightAdj u v) : ¬ R.rightAdj v u := by
  intro h'
  have h1 := R.rightAdj_x h
  have h2 := R.rightAdj_x h'
  linarith [(R.trap u).hx, (R.trap v).hx]

/-- The closed region `⋃ v, (R.trap v).toSet` in `ℂ`. -/
def TrapTreeRegion.region (R : TrapTreeRegion) : Set ℂ :=
  ⋃ v : R.V, (R.trap v).toSet

theorem TrapTreeRegion.mem_region_iff (R : TrapTreeRegion) (z : ℂ) :
    z ∈ R.region ↔ ∃ v : R.V, z ∈ (R.trap v).toSet := by
  simp [TrapTreeRegion.region]

theorem TrapTreeRegion.trap_subset_region (R : TrapTreeRegion) (v : R.V) :
    (R.trap v).toSet ⊆ R.region :=
  Set.subset_iUnion (fun w ↦ (R.trap w).toSet) v

/-- Shared portal `(R.trap u).toSet ∩ (R.trap v).toSet` between adjacent trapezoids. -/
def TrapTreeRegion.portal (R : TrapTreeRegion) (u v : R.V) : Set ℂ :=
  (R.trap u).toSet ∩ (R.trap v).toSet

theorem TrapTreeRegion.mem_portal_iff (R : TrapTreeRegion) (u v : R.V) (z : ℂ) :
    z ∈ R.portal u v ↔ z ∈ (R.trap u).toSet ∧ z ∈ (R.trap v).toSet := by rfl

theorem TrapTreeRegion.portal_comm (R : TrapTreeRegion) (u v : R.V) :
    R.portal u v = R.portal v u := Set.inter_comm _ _

theorem TrapTreeRegion.portal_eq_of_rightAdj (R : TrapTreeRegion) {u v : R.V}
    (h : R.rightAdj u v) :
    R.portal u v =
      {z : ℂ | z.re = (R.trap u).xR ∧
        max ((R.trap u).yBot (R.trap u).xR) ((R.trap v).yBot (R.trap v).xL) ≤ z.im ∧
        z.im ≤ min ((R.trap u).yTop (R.trap u).xR) ((R.trap v).yTop (R.trap v).xL)} := by
  have hx := R.rightAdj_x h
  ext z
  simp only [TrapTreeRegion.portal, Set.mem_inter_iff, ClosedVertTrap.mem_toSet_iff,
    Set.mem_ofPred_eq, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨_, hle1, hb1, ht1⟩, ⟨hge2, _, hb2, ht2⟩⟩
    have hre : z.re = (R.trap u).xR := le_antisymm hle1 (by linarith)
    refine ⟨hre, ⟨hre ▸ hb1, ?_⟩, ⟨hre ▸ ht1, ?_⟩⟩
    · rwa [hre, hx] at hb2
    · rwa [hre, hx] at ht2
  · rintro ⟨hre, ⟨hb1, hb2⟩, ⟨ht1, ht2⟩⟩
    refine ⟨⟨by linarith [(R.trap u).hx], hre.le, hre ▸ hb1, hre ▸ ht1⟩,
      ⟨by linarith, by linarith [(R.trap v).hx], ?_, ?_⟩⟩
    · rwa [hre, hx]
    · rwa [hre, hx]

theorem TrapTreeRegion.portal_subset_chord_left (R : TrapTreeRegion) {u v : R.V}
    (h : R.rightAdj u v) : R.portal u v ⊆ (R.trap v).chord (R.trap v).xL := by
  rw [R.portal_eq_of_rightAdj h]
  rintro z ⟨hre, hb, ht⟩
  exact ⟨hre.trans (R.rightAdj_x h), (le_max_right _ _).trans hb, ht.trans (min_le_right _ _)⟩

theorem TrapTreeRegion.portal_subset_chord_right (R : TrapTreeRegion) {u v : R.V}
    (h : R.rightAdj u v) : R.portal u v ⊆ (R.trap u).chord (R.trap u).xR := by
  rw [R.portal_eq_of_rightAdj h]
  rintro z ⟨hre, hb, ht⟩
  exact ⟨hre, (le_max_left _ _).trans hb, ht.trans (min_le_left _ _)⟩

theorem TrapTreeRegion.portal_nonempty (R : TrapTreeRegion) {u v : R.V}
    (h : R.graph.Adj u v) : (R.portal u v).Nonempty := by
  rcases h with hr | hl
  · rw [R.portal_eq_of_rightAdj hr]
    exact ⟨⟨(R.trap u).xR, max ((R.trap u).yBot (R.trap u).xR) ((R.trap v).yBot (R.trap v).xL)⟩,
      rfl, le_rfl, R.rightAdj_nonempty hr⟩
  · rw [R.portal_comm, R.portal_eq_of_rightAdj hl]
    exact ⟨⟨(R.trap v).xR, max ((R.trap v).yBot (R.trap v).xR) ((R.trap u).yBot (R.trap u).xL)⟩,
      rfl, le_rfl, R.rightAdj_nonempty hl⟩

theorem TrapTreeRegion.convex_portal (R : TrapTreeRegion) (u v : R.V) :
    Convex ℝ (R.portal u v) :=
  (R.trap u).convex_toSet.inter (R.trap v).convex_toSet

theorem TrapTreeRegion.isCompact_region (R : TrapTreeRegion) : IsCompact R.region :=
  isCompact_iUnion fun v ↦ (R.trap v).isCompact_toSet

theorem TrapTreeRegion.intrinsicEDist_ne_top (R : TrapTreeRegion) (p q : ↥R.region) :
    TauCeti.intrinsicEDist p q ≠ ⊤ := by
  obtain ⟨vp, hp⟩ := (R.mem_region_iff p.1).mp p.2
  obtain ⟨vq, hq⟩ := (R.mem_region_iff q.1).mp q.2
  obtain ⟨w⟩ := R.isTree.connected vp vq
  have hwalk : ∀ {a b : R.V} (walk : R.graph.Walk a b) (x y : ↥R.region),
      x.1 ∈ (R.trap a).toSet → y.1 ∈ (R.trap b).toSet → TauCeti.intrinsicEDist x y ≠ ⊤ := by
    intro a b walk
    induction walk with
    | @nil a =>
      intro x y hx hy
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (intrinsicEDist_le_of_convex_sub (R.trap a).convex_toSet (R.trap_subset_region a) x y hx hy)
    | @cons a b c hadj rest ih =>
      intro x y hx hy
      obtain ⟨m, hma, hmb⟩ := R.portal_nonempty hadj
      let m' : ↥R.region := ⟨m, R.trap_subset_region a hma⟩
      have hxm : TauCeti.intrinsicEDist x m' ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (intrinsicEDist_le_of_convex_sub (R.trap a).convex_toSet
            (R.trap_subset_region a) x m' hx hma)
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hxm, ih m' y hmb hy⟩)
        (TauCeti.intrinsicEDist_triangle x m' y)
  exact hwalk w p q hp hq

private lemma trapTree_finite_convex_cover (R : TrapTreeRegion) :
    ∃ (M : ℕ) (F : Fin M → Set ℂ),
      (∀ i, IsClosed (F i)) ∧ R.region = ⋃ i, F i ∧
      (∀ i, ∀ x y : ↥R.region, x.1 ∈ F i → y.1 ∈ F i →
        TauCeti.intrinsicEDist x y ≤ ENNReal.ofReal (1 * dist x.1 y.1)) := by
  let e : Fin (Fintype.card R.V) ≃ R.V := (Fintype.equivFin R.V).symm
  refine ⟨Fintype.card R.V, fun i ↦ (R.trap (e i)).toSet,
    fun i ↦ (R.trap (e i)).isCompact_toSet.isClosed, ?_, fun i x y hx hy ↦ ?_⟩
  · ext z
    simp only [TrapTreeRegion.mem_region_iff, Set.mem_iUnion]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨e.symm v, by simpa using hv⟩, fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩⟩
  · rw [one_mul]
    exact intrinsicEDist_le_of_convex_sub (R.trap (e i)).convex_toSet
      (R.trap_subset_region (e i)) x y hx hy

theorem TrapTreeRegion.continuous_geodesicDist (R : TrapTreeRegion) :
    Continuous (fun pq : ↥R.region × ↥R.region ↦ geodesicDist R.region pq.1 pq.2) := by
  obtain ⟨_, F, hcl, hcov, hlip⟩ := trapTree_finite_convex_cover R
  exact continuous_geodesicDist_of_finite_closed_cover F hcl hcov zero_le_one hlip
    R.intrinsicEDist_ne_top

theorem TrapTreeRegion.exists_geodesicCurve (R : TrapTreeRegion) (p q : ↥R.region) :
    ∃ γ : ℝ → ↥R.region,
      γ 0 = p ∧ γ 1 = q ∧ ContinuousOn γ (Set.Icc 0 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        geodesicDist R.region (γ s) (γ t) = |t - s| * geodesicDist R.region p q) ∧
      eVariationOn γ (Set.Icc 0 1) = TauCeti.intrinsicEDist p q := by
  obtain ⟨_, F, hcl, hcov, hlip⟩ := trapTree_finite_convex_cover R
  exact exists_geodesicCurve_of_finite_closed_cover R.isCompact_region F hcl hcov zero_le_one hlip
    R.intrinsicEDist_ne_top p q

theorem TrapTreeRegion.exists_isGeodesicProjection (R : TrapTreeRegion)
    {L : Set ↥R.region} (hL_comp : IsCompact L) (hL_ne : L.Nonempty) (p : ↥R.region) :
    ∃ pL : ↥R.region, IsGeodesicProjection R.region L p pL := by
  have hcont_p : Continuous (fun r : ↥R.region ↦ geodesicDist R.region p r) :=
    R.continuous_geodesicDist.comp (continuous_const.prodMk continuous_id)
  obtain ⟨pL, hpL_mem, hpL_min⟩ := hL_comp.exists_isMinOn hL_ne hcont_p.continuousOn
  exact ⟨pL, isGeodesicProjection_iff.mpr ⟨hpL_mem, fun r hr ↦ hpL_min hr⟩⟩

end TrapTreeCore

/-! ### 4. Subtree Induction, Edge Cuts, and Vertical Splits -/

section TreeOperations

/-- Any connected induced subgraph of a tree is a tree, and its unique paths coincide with those of
the ambient tree. -/
theorem isTree_induce_of_connected {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {S : Set V} (hconn : (G.induce S).Connected) : (G.induce S).IsTree := by
  refine ⟨hconn, ?_⟩
  intro v c hc
  exact hT.isAcyclic (c.map (SimpleGraph.Embedding.induce (G := G) S).toHom)
    (hc.map (SimpleGraph.Embedding.induce (G := G) S).injective)

/-- Unique-path convexity in a tree: if `A` and `B` are connected in a tree `G` (via induced
subgraphs) and `a, b ∈ A ∩ B`, then the unique `G`-path from `a` to `b` lies in `A ∩ B`. -/
theorem tree_inter_preconnected {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {A B : Set V} (hA : (G.induce A).Preconnected) (hB : (G.induce B).Preconnected) :
    (G.induce (A ∩ B)).Preconnected := by
  classical
  intro a b
  obtain ⟨wA⟩ := hA ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩
  obtain ⟨wB⟩ := hB ⟨a.1, a.2.2⟩ ⟨b.1, b.2.2⟩
  let pA := wA.toPath.1.map (SimpleGraph.Embedding.induce (G := G) A).toHom
  let pB := wB.toPath.1.map (SimpleGraph.Embedding.induce (G := G) B).toHom
  have hpA : pA.IsPath := wA.toPath.2.map (SimpleGraph.Embedding.induce (G := G) A).injective
  have hpB : pB.IsPath := wB.toPath.2.map (SimpleGraph.Embedding.induce (G := G) B).injective
  have heq : pA = pB := (hT.existsUnique_path a.1 b.1).unique hpA hpB
  have hmem : ∀ v ∈ pA.support, v ∈ A ∩ B := by
    intro v hv
    have hvA : v ∈ A := by
      have : v ∈ (wA.toPath.1.support).map (SimpleGraph.Embedding.induce (G := G) A).toHom := by
        rwa [← SimpleGraph.Walk.support_map]
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp this
      exact x.2
    have hvB : v ∈ B := by
      rw [heq] at hv
      have : v ∈ (wB.toPath.1.support).map (SimpleGraph.Embedding.induce (G := G) B).toHom := by
        rwa [← SimpleGraph.Walk.support_map]
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp this
      exact x.2
    exact ⟨hvA, hvB⟩
  exact ⟨pA.induce (A ∩ B) hmem⟩

/-- Induce a `TrapTreeRegion` on any nonempty connected subset `S` of `R.V`. -/
noncomputable def TrapTreeRegion.induceSubtree (R : TrapTreeRegion) (S : Set R.V)
    (hconn : (R.graph.induce S).Connected) : TrapTreeRegion := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  refine
    { V := S
      trap := fun v ↦ R.trap v.1
      rightAdj := fun u v ↦ R.rightAdj u.1 v.1
      rightAdj_x := fun h ↦ R.rightAdj_x h
      rightAdj_nonempty := fun h ↦ R.rightAdj_nonempty h
      isTree := isTree_induce_of_connected R.isTree hconn
      leftDeg_le_two := fun v ↦ ?_
      rightDeg_le_two := fun u ↦ ?_
      star_preconnected := fun z ↦ ?_ }
  · calc {u : S | R.rightAdj u.1 v.1}.ncard
        = (Subtype.val '' {u : S | R.rightAdj u.1 v.1}).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ {u : R.V | R.rightAdj u v.1}.ncard :=
          Set.ncard_le_ncard (by rintro _ ⟨u, hu, rfl⟩; exact hu) (Set.toFinite _)
      _ ≤ 2 := R.leftDeg_le_two v.1
  · calc {v : S | R.rightAdj u.1 v.1}.ncard
        = (Subtype.val '' {v : S | R.rightAdj u.1 v.1}).ncard :=
          (Set.ncard_image_of_injective _ Subtype.val_injective).symm
      _ ≤ {v : R.V | R.rightAdj u.1 v}.ncard :=
          Set.ncard_le_ncard (by rintro _ ⟨v, hv, rfl⟩; exact hv) (Set.toFinite _)
      _ ≤ 2 := R.rightDeg_le_two u.1
  · have hpre := tree_inter_preconnected R.isTree hconn.preconnected (R.star_preconnected z)
    intro a b
    obtain ⟨w⟩ := hpre ⟨a.1.1, a.1.2, a.2⟩ ⟨b.1.1, b.1.2, b.2⟩
    have hmap : ∀ {x y : ↥(S ∩ {v : R.V | z ∈ (R.trap v).toSet})},
        (R.graph.induce (S ∩ {v : R.V | z ∈ (R.trap v).toSet})).Walk x y →
        ((trapTreeGraphOf (fun v : S ↦ R.trap v.1) (fun u v : S ↦ R.rightAdj u.1 v.1)
          (fun h ↦ R.rightAdj_x h)).induce {v : S | z ∈ (R.trap v.1).toSet}).Walk
          ⟨⟨x.1, x.2.1⟩, x.2.2⟩ ⟨⟨y.1, y.2.1⟩, y.2.2⟩ := by
      intro x y walk
      induction walk with
      | nil => exact SimpleGraph.Walk.nil
      | @cons x y c hadj rest ih =>
        have hadj' : ((trapTreeGraphOf (fun v : S ↦ R.trap v.1)
            (fun u v : S ↦ R.rightAdj u.1 v.1) (fun h ↦ R.rightAdj_x h)).induce
            {v : S | z ∈ (R.trap v.1).toSet}).Adj
            ⟨⟨x.1, x.2.1⟩, x.2.2⟩ ⟨⟨y.1, y.2.1⟩, y.2.2⟩ := hadj
        exact SimpleGraph.Walk.cons hadj' ih
    exact ⟨hmap w⟩

theorem TrapTreeRegion.region_induceSubtree (R : TrapTreeRegion) (S : Set R.V)
    (hconn : (R.graph.induce S).Connected) :
    (R.induceSubtree S hconn).region = ⋃ v ∈ S, (R.trap v).toSet := by
  ext z
  simp [TrapTreeRegion.induceSubtree, TrapTreeRegion.mem_region_iff]

/-- Every edge of a tree is a bridge. -/
theorem isBridge_of_isTree {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} (hadj : G.Adj u v) : G.IsBridge s(u, v) := by
  rw [SimpleGraph.isBridge_iff_forall_cycle_notMem hadj]
  intro w p hp
  exact (hT.isAcyclic p hp).elim

/-- The component of `v` after deleting tree edge `s(u, v)` is connected, disjoint from the
component of `u`, and their union is `Set.univ`. -/
theorem tree_deleteEdge_components {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} (hadj : G.Adj u v) :
    let G' := G.deleteEdges {s(u, v)}
    let Au : Set V := {w | G'.Reachable u w}
    let Av : Set V := {w | G'.Reachable v w}
    Disjoint Au Av ∧ Au ∪ Av = Set.univ ∧
      (G.induce Au).Connected ∧ (G.induce Av).Connected ∧
      u ∈ Au ∧ v ∈ Av := by
  classical
  intro G' Au Av
  have hbr : ¬ G'.Reachable u v := SimpleGraph.isBridge_iff.mp (isBridge_of_isTree hT hadj)
  have hdisj : Disjoint Au Av := by
    rw [Set.disjoint_left]
    intro w hwu hwv
    exact hbr (hwu.trans hwv.symm)
  have hcov : Au ∪ Av = Set.univ := by
    ext w
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨p⟩ := hT.connected u w
    have hind : ∀ {x y : V} (walk : G.Walk x y),
        (G'.Reachable u x ∨ G'.Reachable v x) → (G'.Reachable u y ∨ G'.Reachable v y) := by
      intro x y walk
      induction walk with
      | nil => exact id
      | @cons x y z hxy rest ih =>
        intro hx
        apply ih
        by_cases hstep : s(x, y) = s(u, v)
        · rcases Sym2.eq_iff.mp hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (SimpleGraph.Reachable.refl _)
          · exact Or.inl (SimpleGraph.Reachable.refl _)
        · have hxy' : G'.Adj x y := ⟨hxy, by simp [hstep]⟩
          rcases hx with hxu | hxv
          · exact Or.inl (hxu.trans hxy'.reachable)
          · exact Or.inr (hxv.trans hxy'.reachable)
    exact hind p (Or.inl (SimpleGraph.Reachable.refl _))
  have hconn_comp : ∀ r : V, (G.induce {w | G'.Reachable r w}).Connected := by
    intro r
    have hne : Nonempty ↥({w | G'.Reachable r w}) := ⟨⟨r, SimpleGraph.Reachable.refl _⟩⟩
    refine SimpleGraph.Connected.mk fun a b ↦ ?_
    obtain ⟨wa⟩ := a.2
    obtain ⟨wb⟩ := b.2
    let w := wa.reverse.append wb
    have hmem : ∀ x ∈ w.support, G'.Reachable r x := by
      intro x hx
      have hsub := w.takeUntil x hx
      exact a.2.trans ⟨hsub⟩
    let wG := w.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le {s(u, v)}))
    have hmemG : ∀ x ∈ wG.support, G'.Reachable r x := by
      intro x hx
      rw [SimpleGraph.Walk.support_map] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hmem y hy
    exact ⟨wG.induce {w | G'.Reachable r w} hmemG⟩
  exact ⟨hdisj, hcov, hconn_comp u, hconn_comp v,
    SimpleGraph.Reachable.refl _, SimpleGraph.Reachable.refl _⟩

/-- Every walk in `G` from a vertex in `Au` to a vertex in `Av` traverses edge `s(u, v)`. -/
theorem walk_mem_edge_of_deleteEdge {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {u v : V} (hadj : G.Adj u v) {a b : V}
    (ha : (G.deleteEdges {s(u, v)}).Reachable u a)
    (hb : (G.deleteEdges {s(u, v)}).Reachable v b)
    (w : G.Walk a b) : u ∈ w.support ∧ v ∈ w.support := by
  let G' := G.deleteEdges {s(u, v)}
  have hbr : ¬ G'.Reachable u v := SimpleGraph.isBridge_iff.mp (isBridge_of_isTree hT hadj)
  have haux : ∀ {x y : V} (walk : G.Walk x y),
      G'.Reachable u x → G'.Reachable v y → u ∈ walk.support ∧ v ∈ walk.support := by
    intro x y walk
    induction walk with
    | @nil x =>
      intro hxu hxv
      exact absurd (hxu.trans hxv.symm) hbr
    | @cons x y z hxy rest ih =>
      intro hxu hzv
      by_cases hstep : s(x, y) = s(u, v)
      · rcases Sym2.eq_iff.mp hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨SimpleGraph.Walk.start_mem_support _, by
            rw [SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)⟩
        · exact ⟨by
            rw [SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _),
            SimpleGraph.Walk.start_mem_support _⟩
      · have hyu : G'.Reachable u y := hxu.trans (SimpleGraph.Adj.reachable ⟨hxy, by simp [hstep]⟩)
        obtain ⟨hu, hv⟩ := ih hyu hzv
        exact ⟨by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hu,
          by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hv⟩
  exact haux w ha hb

/-- The `u`-side `TrapTreeRegion` obtained by deleting edge `s(u, v)` from `R.graph`. -/
noncomputable def TrapTreeRegion.edgeSide (R : TrapTreeRegion) {u v : R.V}
    (hadj : R.graph.Adj u v) : TrapTreeRegion :=
  R.induceSubtree {w | (R.graph.deleteEdges {s(u, v)}).Reachable u w}
    (tree_deleteEdge_components R.isTree hadj).2.2.1

theorem TrapTreeRegion.region_edgeSide (R : TrapTreeRegion) {u v : R.V} (hadj : R.graph.Adj u v) :
    (R.edgeSide hadj).region =
      ⋃ w ∈ {w | (R.graph.deleteEdges {s(u, v)}).Reachable u w}, (R.trap w).toSet :=
  R.region_induceSubtree _ _

theorem TrapTreeRegion.edgeSide_subset (R : TrapTreeRegion) {u v : R.V} (hadj : R.graph.Adj u v) :
    (R.edgeSide hadj).region ⊆ R.region := by
  rw [R.region_edgeSide hadj]
  intro z hz
  obtain ⟨w, _, hw⟩ := Set.mem_iUnion₂.mp hz
  exact R.trap_subset_region w hw

theorem TrapTreeRegion.edgeSide_union (R : TrapTreeRegion) {u v : R.V} (hadj : R.graph.Adj u v) :
    (R.edgeSide hadj).region ∪ (R.edgeSide hadj.symm).region = R.region := by
  have hcomp := tree_deleteEdge_components R.isTree hadj
  have hsymm : R.graph.deleteEdges {s(v, u)} = R.graph.deleteEdges {s(u, v)} := by
    rw [Sym2.eq_swap]
  rw [R.region_edgeSide hadj, R.region_edgeSide hadj.symm, hsymm]
  ext z
  simp only [Set.mem_union, Set.mem_iUnion, TrapTreeRegion.mem_region_iff]
  constructor
  · rintro (⟨w, _, hw⟩ | ⟨w, _, hw⟩) <;> exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    have hmem : w ∈ {w | (R.graph.deleteEdges {s(u, v)}).Reachable u w} ∪
        {w | (R.graph.deleteEdges {s(u, v)}).Reachable v w} :=
      hcomp.2.1.symm ▸ Set.mem_univ w
    rcases hmem with hu | hv
    · exact Or.inl ⟨w, hu, hw⟩
    · exact Or.inr ⟨w, hv, hw⟩

theorem TrapTreeRegion.edgeSide_inter (R : TrapTreeRegion) {u v : R.V} (hadj : R.graph.Adj u v) :
    (R.edgeSide hadj).region ∩ (R.edgeSide hadj.symm).region = R.portal u v := by
  have hsymm : R.graph.deleteEdges {s(v, u)} = R.graph.deleteEdges {s(u, v)} := by
    rw [Sym2.eq_swap]
  rw [R.region_edgeSide hadj, R.region_edgeSide hadj.symm, hsymm]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_iUnion, TrapTreeRegion.portal]
  constructor
  · rintro ⟨⟨a, ha, hza⟩, ⟨b, hb, hzb⟩⟩
    obtain ⟨w⟩ := R.star_preconnected z ⟨a, hza⟩ ⟨b, hzb⟩
    let w' : (R.graph.induce {x : R.V | z ∈ (R.trap x).toSet}).Walk ⟨a, hza⟩ ⟨b, hzb⟩ := w
    let wG := w'.map (SimpleGraph.Embedding.induce (G := R.graph)
      {x : R.V | z ∈ (R.trap x).toSet}).toHom
    obtain ⟨hu, hv⟩ := walk_mem_edge_of_deleteEdge R.isTree hadj ha hb wG
    have hmem : ∀ x ∈ wG.support, z ∈ (R.trap x).toSet := by
      intro x hx
      dsimp only [wG] at hx
      rw [SimpleGraph.Walk.support_map] at hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact y.2
    exact ⟨hmem u hu, hmem v hv⟩
  · rintro ⟨hzu, hzv⟩
    exact ⟨⟨u, SimpleGraph.Reachable.refl _, hzu⟩, ⟨v, SimpleGraph.Reachable.refl _, hzv⟩⟩

theorem TrapTreeRegion.geodesicDist_edgeSide (R : TrapTreeRegion) {u v : R.V}
    (hadj : R.graph.Adj u v) (p q : ↥(R.edgeSide hadj).region) :
    geodesicDist (R.edgeSide hadj).region p q =
      geodesicDist R.region ⟨p.1, R.edgeSide_subset hadj p.2⟩
        ⟨q.1, R.edgeSide_subset hadj q.2⟩ := by
  have hportal_sub : R.portal u v ⊆ (R.edgeSide hadj).region := by
    rw [R.region_edgeSide hadj]
    intro z hz
    exact Set.mem_iUnion₂.mpr ⟨u, SimpleGraph.Reachable.refl _, hz.1⟩
  exact geodesicDist_eq_of_convex_separator
    (R.edgeSide hadj).isCompact_region.isClosed
    (R.edgeSide hadj.symm).isCompact_region.isClosed
    (R.edgeSide_union hadj)
    (R.edgeSide_inter hadj).subset
    (R.convex_portal u v)
    hportal_sub
    (R.edgeSide hadj).intrinsicEDist_ne_top
    R.intrinsicEDist_ne_top
    R.exists_geodesicCurve
    p q

end TreeOperations

/-! ### 5. Weighted Tree Centroid -/

section BalancedCutting

/-- **Weighted tree centroid**: every finite weighted tree `(G, wt)` has a vertex `c` such that
every branch of `G \ {c}` has total weight at most `(∑ v, wt v) / 2`. -/
theorem exists_tree_centroid {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hT : G.IsTree) (wt : V → ℕ) :
    ∃ c : V, ∀ u : V, G.Adj c u → ∀ S : Finset V,
      (∀ w, w ∈ S ↔ (G.deleteEdges {s(c, u)}).Reachable u w) →
      ∑ w ∈ S, wt w ≤ (∑ v : V, wt v) / 2 := by
  classical
  set W := ∑ v : V, wt v
  let compWt : V → V → ℕ := fun x y ↦
    ∑ w ∈ Finset.univ.filter (fun w ↦ (G.deleteEdges {s(x, y)}).Reachable y w), wt w
  have hcomp_sum : ∀ {x y : V} (hadj : G.Adj x y), compWt x y + compWt y x = W := by
    intro x y hadj
    have hcomp := tree_deleteEdge_components hT hadj
    have hsymm : G.deleteEdges {s(y, x)} = G.deleteEdges {s(x, y)} := by rw [Sym2.eq_swap]
    dsimp only [compWt]
    rw [hsymm]
    have hdisj : Disjoint
        (Finset.univ.filter (fun w ↦ (G.deleteEdges {s(x, y)}).Reachable y w))
        (Finset.univ.filter (fun w ↦ (G.deleteEdges {s(x, y)}).Reachable x w)) := by
      rw [Finset.disjoint_left]
      intro w hwy hwx
      exact Set.disjoint_left.mp hcomp.1 (by simpa using hwx) (by simpa using hwy)
    rw [← Finset.sum_union hdisj]
    have hunion :
        Finset.univ.filter (fun w ↦ (G.deleteEdges {s(x, y)}).Reachable y w) ∪
        Finset.univ.filter (fun w ↦ (G.deleteEdges {s(x, y)}).Reachable x w) = Finset.univ := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hmem : w ∈ {w | (G.deleteEdges {s(x, y)}).Reachable x w} ∪
          {w | (G.deleteEdges {s(x, y)}).Reachable y w} := hcomp.2.1.symm ▸ Set.mem_univ w
      exact hmem.symm
    rw [hunion]
  -- Greedy descent along edges with `compWt x y > W / 2` never backtracks, hence is a path.
  by_contra hno
  push Not at hno
  have hstep : ∀ x : V, ∃ y : V, G.Adj x y ∧ W / 2 < compWt x y := by
    intro x
    obtain ⟨y, hadj, S, hS, hgt⟩ := hno x
    have hSeq : S = Finset.univ.filter (fun w ↦ (G.deleteEdges {s(x, y)}).Reachable y w) := by
      ext w; simp [hS]
    exact ⟨y, hadj, by dsimp only [compWt]; rwa [← hSeq]⟩
  choose next hnext_adj hnext_gt using hstep
  have hno_back : ∀ x : V, next (next x) ≠ x := by
    intro x heq
    have h1 := hnext_gt x
    have h2 := hnext_gt (next x)
    rw [heq] at h2
    have hsum := hcomp_sum (hnext_adj x)
    omega
  obtain ⟨v0⟩ := hT.connected.nonempty
  let seq : ℕ → V := Nat.rec v0 (fun _ prev ↦ next prev)
  have hseq_succ : ∀ n, seq (n + 1) = next (seq n) := fun _ ↦ rfl
  have hwalk : ∀ n : ℕ, ∃ p : G.Walk v0 (seq n), p.IsPath ∧
      (∀ k : ℕ, k ≤ n → seq k ∈ p.support) ∧
      (∀ k : ℕ, k < n → p.getVert k = seq k) ∧ p.length = n := by
    intro n
    induction n with
    | zero =>
      refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, ?_, ?_, rfl⟩
      · intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        exact SimpleGraph.Walk.start_mem_support _
      · intro k hk; exact (Nat.not_lt_zero k hk).elim
    | succ n ih =>
      obtain ⟨p, hp_path, hp_supp, hp_get, hp_len⟩ := ih
      let e_walk : G.Walk (seq n) (seq (n + 1)) :=
        SimpleGraph.Walk.cons (hnext_adj (seq n)) SimpleGraph.Walk.nil
      let p' := p.append e_walk
      have hseq_ne : seq (n + 1) ∉ p.support := by
        intro hmem
        have hlen_drop : 0 < (p.dropUntil (seq (n + 1)) hmem).length := by
          by_contra h0
          have h0' : (p.dropUntil (seq (n + 1)) hmem).length = 0 := by omega
          have heq := SimpleGraph.Walk.eq_of_length_eq_zero h0'
          exact (hnext_adj (seq n)).ne heq.symm
        have hlen_ne1 : (p.dropUntil (seq (n + 1)) hmem).length ≠ 1 := by
          intro h1
          have hn_pos : 0 < n := by
            by_contra hn0; have hn0' : n = 0 := by omega
            have hlen_d := SimpleGraph.Walk.length_dropUntil_le_length p hmem
            omega
          have htake_len : (p.takeUntil (seq (n + 1)) hmem).length = n - 1 := by
            have := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec p hmem)
            rw [SimpleGraph.Walk.length_append, hp_len, h1] at this
            omega
          have hget_prev : p.getVert (n - 1) = seq (n + 1) := by
            have hspec := SimpleGraph.Walk.take_spec p hmem
            have hgv := SimpleGraph.Walk.getVert_append (p.takeUntil (seq (n + 1)) hmem)
              (p.dropUntil (seq (n + 1)) hmem) (n - 1)
            rw [hspec, htake_len] at hgv
            simpa using hgv
          have hprev_eq : seq (n - 1) = seq (n + 1) := by
            rw [← hp_get (n - 1) (by omega), hget_prev]
          have hsucc_eq : seq (n + 1) = next (next (seq (n - 1))) := by
            have hstep_n : seq n = next (seq (n - 1)) := by
              cases n with
              | zero => omega
              | succ m => rfl
            rw [hseq_succ, hstep_n]
          exact hno_back (seq (n - 1)) (hsucc_eq.symm.trans hprev_eq.symm)
        have h_no_edge : ∀ {u v : V} (q : G.Walk u v), q.IsPath → 2 ≤ q.length →
            s(v, u) ∉ q.edges := by
          intro u v q hq_p hlen hedge
          cases q with
          | nil => simp at hlen
          | @cons _ b _ hab rest =>
            cases rest with
            | nil => simp at hlen
            | @cons _ c _ hbc rest' =>
              have hnd := hq_p.support_nodup
              rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hedge
              rcases hedge with hfst | hrest
              · rcases Sym2.eq_iff.mp hfst with ⟨_, hub⟩ | ⟨hvb, _⟩
                · exact hab.ne hub
                · subst hvb
                  have hmem_end : v ∈ rest'.support := SimpleGraph.Walk.end_mem_support rest'
                  have hnd2 := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
                  exact absurd hmem_end hnd2
              · have hmem_u : u ∈ (SimpleGraph.Walk.cons hbc rest').support :=
                  SimpleGraph.Walk.snd_mem_support_of_mem_edges _ hrest
                have hnd1 := (List.nodup_cons.mp hnd).1
                exact absurd hmem_u hnd1
        set q_sub := p.dropUntil (seq (n + 1)) hmem
        have hq_path : q_sub.IsPath := hp_path.dropUntil hmem
        let cyc := SimpleGraph.Walk.cons (hnext_adj (seq n)) q_sub
        have hcyc : cyc.IsCycle := by
          rw [SimpleGraph.Walk.cons_isCycle_iff]
          exact ⟨hq_path, h_no_edge q_sub hq_path (by omega)⟩
        exact hT.isAcyclic cyc hcyc
      have hsupp' : p'.support = p.support ++ [seq (n + 1)] := by
        simp [p', e_walk, SimpleGraph.Walk.support_append, hseq_succ]
      have hp'_path : p'.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, hsupp', List.nodup_append]
        refine ⟨hp_path.support_nodup, List.nodup_singleton _, fun x hx y hy heq ↦ ?_⟩
        rw [List.mem_singleton] at hy; subst hy; subst heq
        exact hseq_ne hx
      refine ⟨p', hp'_path, ?_, ?_, ?_⟩
      · intro k hk
        rw [hsupp', List.mem_append, List.mem_singleton]
        rcases Nat.eq_or_lt_of_le hk with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl (hp_supp k (by omega))
      · intro k hk
        have hgv := SimpleGraph.Walk.getVert_append p e_walk k
        rw [hp_len] at hgv
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
        · simpa using hgv
        · simp only [hlt, ↓reduceIte] at hgv
          exact hgv.trans (hp_get k hlt)
      · simp [p', e_walk, hp_len]
  obtain ⟨p, hp_path, _, _, hp_len⟩ := hwalk (Fintype.card V)
  have hcard : p.support.length ≤ Fintype.card V :=
    hp_path.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support, hp_len] at hcard
  omega

end BalancedCutting

end Papers.arxiv_2103_05931
