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

public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import Papers.arxiv_2101_00053.IntervalDynamics
public import Papers.arxiv_2101_00053.XorExamples

/-!
# Non-Chaotic Pairs in the Section 3.2 Numerical Experiments Table

This module formalizes unit-interval invariance, discontinuity at jump points for `betaMap 2`
combinations, failure of topological transitivity, and failure of metric Devaney chaos on $[0, 1]$
for the seven genuinely non-chaotic off-diagonal pairs (`D xor C`, `D xor L`, `D xor T`, `D xor S`,
`C xor L`, `C xor T`, `L xor T`) in Section 3.2 of Chemlal's paper, using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2101_00053

open Filter Function Set
open scoped Topology

/-! ### 3. The seven genuinely non-chaotic table pairs -/

section NonChaoticTablePairs

private lemma not_isTopologicallyTransitive_of_invariant_subset {f : ℝ → ℝ}
    (hmaps : MapsTo f (Icc 0 1) (Icc 0 1)) {K U V : Set ℝ} (hK : MapsTo f K K)
    (hU_open : IsOpen U) (hU_ne : (U ∩ Icc 0 1).Nonempty) (hU_sub : U ∩ Icc 0 1 ⊆ K)
    (hV_open : IsOpen V) (hV_ne : (V ∩ Icc 0 1).Nonempty) (hdisj : Disjoint K V) :
    ¬ Dynamics.IsTopologicallyTransitive (hmaps.restrict f (Icc 0 1) (Icc 0 1)) := by
  intro htrans
  obtain ⟨xU, hxU_V, hxU_I⟩ := hU_ne
  obtain ⟨xV, hxV_V, hxV_I⟩ := hV_ne
  obtain ⟨n, _, ⟨x, hxU, rfl⟩, hyV⟩ := Dynamics.isTopologicallyTransitive_iff.mp htrans
    (Subtype.val ⁻¹' U) (Subtype.val ⁻¹' V)
    (hU_open.preimage continuous_subtype_val) ⟨⟨xU, hxU_I⟩, hxU_V⟩
    (hV_open.preimage continuous_subtype_val) ⟨⟨xV, hxV_I⟩, hxV_V⟩
  have hcoe : ((hmaps.restrict f (Icc 0 1) (Icc 0 1))^[n] x : ℝ) = f^[n] x.1 :=
    Function.Semiconj.iterate_right
      (fun _ ↦ rfl : Semiconj Subtype.val (hmaps.restrict f (Icc 0 1) (Icc 0 1)) f) n x
  have hfn_K : f^[n] x.1 ∈ K := (hK.iterate n) (hU_sub ⟨hxU, x.2⟩)
  have hfn_V : f^[n] x.1 ∈ V := by change _ ∈ V at hyV; rwa [hcoe] at hyV
  exact Disjoint.notMem_of_mem_left hdisj hfn_K hfn_V

private lemma not_isTopologicallyTransitive_of_invariant_Icc_zero {f : ℝ → ℝ}
    (hmaps : MapsTo f (Icc 0 1) (Icc 0 1)) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hK : MapsTo f (Icc 0 b) (Icc 0 b)) :
    ¬ Dynamics.IsTopologicallyTransitive (hmaps.restrict f (Icc 0 1) (Icc 0 1)) :=
  not_isTopologicallyTransitive_of_invariant_subset hmaps hK
    (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) b))
    ⟨b / 2, ⟨⟨half_pos hb0, half_lt_self hb0⟩, ⟨by linarith, by linarith⟩⟩⟩
    (fun _ hx ↦ ⟨hx.1.1.le, hx.1.2.le⟩)
    (isOpen_Ioo : IsOpen (Ioo b 1))
    ⟨(b + 1) / 2, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    (disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1])

private lemma not_transOn_of_not_trans {f : ℝ → ℝ} (hmaps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hnot : ¬ Dynamics.IsTopologicallyTransitive (hmaps.restrict f (Icc 0 1) (Icc 0 1))) :
    ¬ Dynamics.IsTopologicallyTransitiveOn f (Icc 0 1) :=
  fun h ↦ hnot ((isTopologicallyTransitiveOn_iff_restrict hmaps).mp h)

private lemma not_isMetricDevaneyChaoticOn_of_not_transitive {f : ℝ → ℝ}
    (hmaps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hnot : ¬ Dynamics.IsTopologicallyTransitive (hmaps.restrict f (Icc 0 1) (Icc 0 1))) :
    ¬ Dynamics.IsMetricDevaneyChaoticOn f (Icc 0 1) :=
  fun h ↦ hnot
    ((Dynamics.isMetricDevaneyChaoticOn_iff_of_mapsTo hmaps).mp h).isTopologicallyTransitive

private lemma betaTwo_of_lt_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1 / 2) :
    Dynamics.betaMap 2 x = 2 * x := by
  rw [Dynamics.betaMap_apply, Int.fract_eq_iff]; exact ⟨by linarith, by linarith, 0, by norm_num⟩

private lemma betaTwo_of_half_le_lt_one {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x < 1) :
    Dynamics.betaMap 2 x = 2 * x - 1 := by
  rw [Dynamics.betaMap_apply, Int.fract_eq_iff]
  exact ⟨by linarith, by linarith, 1, by push_cast; ring⟩

private lemma betaTwo_one : Dynamics.betaMap 2 1 = 0 := by
  rw [Dynamics.betaMap_apply]; norm_num

private lemma mapsTo_betaTwo_unitIcc : MapsTo (Dynamics.betaMap 2) (Icc 0 1) (Icc 0 1) :=
  fun x _ ↦ ⟨(Dynamics.betaMap_mem_Ico 2 x).1, (Dynamics.betaMap_mem_Ico 2 x).2.le⟩

private lemma tendsto_sub_inv_add_five (x₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ x₀ - 1 / ((n : ℝ) + 5)) atTop (𝓝 x₀) := by
  have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 5)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop).atTop_add
        tendsto_const_nhds)
  simpa only [sub_zero] using tendsto_const_nhds.sub ht

private lemma not_continuousOn_of_left_limit_ne {f : ℝ → ℝ} {x₀ L : ℝ}
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hx₀_pos : 1 / 4 ≤ x₀) (hL : L ≠ f x₀)
    (hlim : Tendsto (fun n : ℕ ↦ f (x₀ - 1 / ((n : ℝ) + 5))) atTop (𝓝 L)) :
    ¬ ContinuousOn f (Icc 0 1) := by
  intro hcont
  let seq : ℕ → ℝ := fun n ↦ x₀ - 1 / ((n : ℝ) + 5)
  have hmem : ∀ n : ℕ, seq n ∈ Icc (0 : ℝ) 1 := fun n ↦ by
    have h1 : (0 : ℝ) < (n : ℝ) + 5 := by positivity
    have h2 : 1 / ((n : ℝ) + 5) ≤ 1 / 5 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by linarith [hx₀_pos], by linarith [hx₀.2, one_div_pos.mpr h1]⟩
  have hwithin : Tendsto seq atTop (𝓝[Icc 0 1] x₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq (tendsto_sub_inv_add_five x₀)
      (Filter.Eventually.of_forall hmem)
  exact hL (tendsto_nhds_unique hlim ((hcont x₀ hx₀).tendsto.comp hwithin))

private lemma not_continuousOn_betaTwo_one {g : ℝ → ℝ} (hg : Continuous g) (hg1 : g 1 = 1) :
    ¬ ContinuousOn (mapXor (Dynamics.betaMap 2) g) (Icc 0 1) := by
  refine not_continuousOn_of_left_limit_ne (x₀ := 1) (L := 0) ⟨zero_le_one, le_rfl⟩
    (by norm_num) ?_ ?_
  · rw [mapXor_eq_abs_sub, betaTwo_one, hg1]; norm_num
  · have heq :
        (fun n : ℕ ↦ mapXor (Dynamics.betaMap 2) g (1 - 1 / ((n : ℝ) + 5))) =
          fun n : ℕ ↦ |(2 * (1 - 1 / ((n : ℝ) + 5)) - 1) - g (1 - 1 / ((n : ℝ) + 5))| := by
      funext n
      have hpos : (0 : ℝ) < (n : ℝ) + 5 := by positivity
      have hle : 1 / ((n : ℝ) + 5) ≤ 1 / 5 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [mapXor_eq_abs_sub,
        betaTwo_of_half_le_lt_one (by linarith) (by linarith [one_div_pos.mpr hpos])]
    have hcont : Continuous (fun y : ℝ ↦ |(2 * y - 1) - g y|) :=
      (((continuous_const.mul continuous_id).sub continuous_const).sub hg).abs
    have hval : |(2 * (1 : ℝ) - 1) - g 1| = 0 := by rw [hg1]; norm_num
    rw [heq, ← hval]
    exact hcont.continuousAt.tendsto.comp (tendsto_sub_inv_add_five 1)

private lemma not_continuousOn_betaTwo_half {g : ℝ → ℝ} (hg : Continuous g)
    (hgh : g (1 / 2) = 1) :
    ¬ ContinuousOn (mapXor (Dynamics.betaMap 2) g) (Icc 0 1) := by
  refine not_continuousOn_of_left_limit_ne (x₀ := 1 / 2) (L := 0) ⟨by norm_num, by norm_num⟩
    (by norm_num) ?_ ?_
  · rw [mapXor_eq_abs_sub, betaTwo_of_half_le_lt_one le_rfl (by norm_num), hgh]; norm_num
  · have heq :
        (fun n : ℕ ↦ mapXor (Dynamics.betaMap 2) g (1 / 2 - 1 / ((n : ℝ) + 5))) =
          fun n : ℕ ↦ |2 * (1 / 2 - 1 / ((n : ℝ) + 5)) - g (1 / 2 - 1 / ((n : ℝ) + 5))| := by
      funext n
      have hpos : (0 : ℝ) < (n : ℝ) + 5 := by positivity
      have hle : 1 / ((n : ℝ) + 5) ≤ 1 / 5 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [mapXor_eq_abs_sub,
        betaTwo_of_lt_half (by linarith) (by linarith [one_div_pos.mpr hpos])]
    have hcont : Continuous (fun y : ℝ ↦ |2 * y - g y|) :=
      ((continuous_const.mul continuous_id).sub hg).abs
    have hval : |2 * (1 / 2 : ℝ) - g (1 / 2)| = 0 := by rw [hgh]; norm_num
    rw [heq, ← hval]
    exact hcont.continuousAt.tendsto.comp (tendsto_sub_inv_add_five (1 / 2))

private lemma cubic_sub_two_mul_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx_half : x ≤ 1 / 2) :
    -(3 / 5 : ℝ) ≤ 16 * x ^ 3 - 24 * x ^ 2 + 7 * x ∧
      16 * x ^ 3 - 24 * x ^ 2 + 7 * x ≤ 3 / 5 := by
  have h1 : (1 : ℝ) ≤ (4 * x - 3) ^ 2 := by nlinarith
  have h2 : -x ≤ 16 * x ^ 3 - 24 * x ^ 2 + 7 * x := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr h1)]
  have hsos :
      3 / 5 - (16 * x ^ 3 - 24 * x ^ 2 + 7 * x) =
        16 * (1 / 2 - x) * (x - 1 / 8) ^ 2 + 12 * (x - 19 / 96) ^ 2 + 19 / 3840 := by ring
  have hp1 : 0 ≤ 16 * (1 / 2 - x) * (x - 1 / 8) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  have hp2 : 0 ≤ 12 * (x - 19 / 96) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  exact ⟨by linarith, by linarith⟩

/-! #### 3.1 Doubling map XOR cubic map (`D xor C`) -/

/-- `mapXor (Dynamics.betaMap 2) cubicMap` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_mapXor_betaTwo_cubicMap_unitIcc :
    MapsTo (mapXor (Dynamics.betaMap 2) cubicMap) (Icc 0 1) (Icc 0 1) :=
  mapsTo_mapXor_unitIcc_self mapsTo_betaTwo_unitIcc mapsTo_cubicMap_unitIcc

/-- `mapXor (Dynamics.betaMap 2) cubicMap` is not continuous on $[0, 1]$ (jump at $x = 1$). -/
theorem not_continuousOn_mapXor_betaTwo_cubicMap_unitIcc :
    ¬ ContinuousOn (mapXor (Dynamics.betaMap 2) cubicMap) (Icc 0 1) :=
  not_continuousOn_betaTwo_one continuous_cubicMap cubicMap_one

private lemma mapsTo_betaTwo_cubicMap_three_fifths :
    MapsTo (mapXor (Dynamics.betaMap 2) cubicMap) (Icc 0 (3 / 5)) (Icc 0 (3 / 5)) := by
  rintro x ⟨hx0, hx35⟩
  rw [mapXor_eq_abs_sub]
  refine ⟨abs_nonneg _, abs_le.mpr ?_⟩
  rcases lt_or_ge x (1 / 2) with hx_lt | hx_ge
  · rw [betaTwo_of_lt_half hx0 hx_lt, cubicMap_apply,
      show 2 * x - (16 * x ^ 3 - 24 * x ^ 2 + 9 * x) = -(16 * x ^ 3 - 24 * x ^ 2 + 7 * x) by ring]
    obtain ⟨hlo, hhi⟩ := cubic_sub_two_mul_bounds hx0 hx_lt.le
    exact ⟨by linarith, by linarith⟩
  · rw [betaTwo_of_half_le_lt_one hx_ge (hx35.trans_lt (by norm_num)), cubicMap_apply,
      show (2 * x - 1) - (16 * x ^ 3 - 24 * x ^ 2 + 9 * x) =
        -16 * (x - 1 / 2) ^ 3 + 5 * (x - 1 / 2) - 1 / 2 by ring]
    have ht : x - 1 / 2 ∈ Icc (0 : ℝ) (1 / 10) := ⟨by linarith, by linarith⟩
    have hcube0 : 0 ≤ (x - 1 / 2) ^ 3 := pow_nonneg ht.1 3
    have hcube1 : (x - 1 / 2) ^ 3 ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ ht.1 ht.2 3
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The restriction of `mapXor (Dynamics.betaMap 2) cubicMap` to $[0, 1]$ is not topologically
transitive (since $[0, 3 / 5]$ is forward-invariant). -/
theorem not_isTopologicallyTransitive_mapXor_betaTwo_cubicMap_unitIcc :
    ¬ Dynamics.IsTopologicallyTransitive
      (mapsTo_mapXor_betaTwo_cubicMap_unitIcc.restrict
        (mapXor (Dynamics.betaMap 2) cubicMap) (Icc 0 1) (Icc 0 1)) :=
  not_isTopologicallyTransitive_of_invariant_Icc_zero mapsTo_mapXor_betaTwo_cubicMap_unitIcc
    (by norm_num) (by norm_num) mapsTo_betaTwo_cubicMap_three_fifths

/-- `mapXor (Dynamics.betaMap 2) cubicMap` is not topologically transitive on $[0, 1]$. -/
theorem not_isTopologicallyTransitiveOn_mapXor_betaTwo_cubicMap_unitIcc :
    ¬ Dynamics.IsTopologicallyTransitiveOn (mapXor (Dynamics.betaMap 2) cubicMap) (Icc 0 1) :=
  not_transOn_of_not_trans mapsTo_mapXor_betaTwo_cubicMap_unitIcc
    not_isTopologicallyTransitive_mapXor_betaTwo_cubicMap_unitIcc

/-- `mapXor (Dynamics.betaMap 2) cubicMap` is not metric Devaney chaotic on $[0, 1]$. -/
theorem not_isMetricDevaneyChaoticOn_mapXor_betaTwo_cubicMap :
    ¬ Dynamics.IsMetricDevaneyChaoticOn (mapXor (Dynamics.betaMap 2) cubicMap) (Icc 0 1) :=
  not_isMetricDevaneyChaoticOn_of_not_transitive mapsTo_mapXor_betaTwo_cubicMap_unitIcc
    not_isTopologicallyTransitive_mapXor_betaTwo_cubicMap_unitIcc

/-! #### 3.2 Doubling map XOR logistic map (`D xor L`) -/

/-- `mapXor (Dynamics.betaMap 2) Dynamics.fullLogisticMap` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_mapXor_betaTwo_fullLogisticMap_unitIcc :
    MapsTo (mapXor (Dynamics.betaMap 2) Dynamics.fullLogisticMap) (Icc 0 1) (Icc 0 1) :=
  mapsTo_mapXor_unitIcc_self mapsTo_betaTwo_unitIcc Dynamics.mapsTo_fullLogisticMap_unitInterval

/-- `mapXor (Dynamics.betaMap 2) Dynamics.fullLogisticMap` is not continuous on $[0, 1]$ (jump at
$x = 1 / 2$). -/
theorem not_continuousOn_mapXor_betaTwo_fullLogisticMap_unitIcc :
    ¬ ContinuousOn (mapXor (Dynamics.betaMap 2) Dynamics.fullLogisticMap) (Icc 0 1) :=
  not_continuousOn_betaTwo_half Dynamics.continuous_fullLogisticMap Dynamics.fullLogisticMap_half

private lemma mapsTo_betaTwo_fullLogisticMap_quarter :
    MapsTo (mapXor (Dynamics.betaMap 2) Dynamics.fullLogisticMap)
      (Icc 0 (1 / 4)) (Icc 0 (1 / 4)) := by
  rintro x ⟨hx0, hx14⟩
  rw [mapXor_eq_abs_sub, betaTwo_of_lt_half hx0 (hx14.trans_lt (by norm_num)),
    Dynamics.fullLogisticMap_apply, show 2 * x - 4 * x * (1 - x) = -2 * x * (1 - 2 * x) by ring,
    abs_of_nonpos (by nlinarith)]
  exact ⟨by nlinarith, by nlinarith [sq_nonneg (2 * x - 1 / 2)]⟩

/-- The restriction of `mapXor (Dynamics.betaMap 2) Dynamics.fullLogisticMap` to $[0, 1]$ is not
topologically transitive (since $[0, 1 / 4]$ is forward-invariant). -/
theorem not_isTopologicallyTransitive_mapXor_betaTwo_fullLogisticMap_unitIcc :
    ¬ Dynamics.IsTopologicallyTransitive
      (mapsTo_mapXor_betaTwo_fullLogisticMap_unitIcc.restrict
        (mapXor (Dynamics.betaMap 2) Dynamics.fullLogisticMap) (Icc 0 1) (Icc 0 1)) :=
  not_isTopologicallyTransitive_of_invariant_Icc_zero
    mapsTo_mapXor_betaTwo_fullLogisticMap_unitIcc (by norm_num) (by norm_num)
    mapsTo_betaTwo_fullLogisticMap_quarter

/-- `mapXor (Dynamics.betaMap 2) Dynamics.fullLogisticMap` is not topologically transitive on
$[0, 1]$. -/
theorem not_isTopologicallyTransitiveOn_mapXor_betaTwo_fullLogisticMap_unitIcc :
    ¬ Dynamics.IsTopologicallyTransitiveOn
      (mapXor (Dynamics.betaMap 2) Dynamics.fullLogisticMap) (Icc 0 1) :=
  not_transOn_of_not_trans mapsTo_mapXor_betaTwo_fullLogisticMap_unitIcc
    not_isTopologicallyTransitive_mapXor_betaTwo_fullLogisticMap_unitIcc

/-- `mapXor (Dynamics.betaMap 2) Dynamics.fullLogisticMap` is not metric Devaney chaotic on
$[0, 1]$. -/
theorem not_isMetricDevaneyChaoticOn_mapXor_betaTwo_fullLogisticMap :
    ¬ Dynamics.IsMetricDevaneyChaoticOn
      (mapXor (Dynamics.betaMap 2) Dynamics.fullLogisticMap) (Icc 0 1) :=
  not_isMetricDevaneyChaoticOn_of_not_transitive mapsTo_mapXor_betaTwo_fullLogisticMap_unitIcc
    not_isTopologicallyTransitive_mapXor_betaTwo_fullLogisticMap_unitIcc

/-! #### 3.3 Doubling map XOR tent map (`D xor T`) -/

/-- `mapXor (Dynamics.betaMap 2) Dynamics.tentMap` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_mapXor_betaTwo_tentMap_unitIcc :
    MapsTo (mapXor (Dynamics.betaMap 2) Dynamics.tentMap) (Icc 0 1) (Icc 0 1) :=
  mapsTo_mapXor_unitIcc_self mapsTo_betaTwo_unitIcc Dynamics.mapsTo_tentMap_Icc

/-- `mapXor (Dynamics.betaMap 2) Dynamics.tentMap` is not continuous on $[0, 1]$ (jump at
$x = 1 / 2$). -/
theorem not_continuousOn_mapXor_betaTwo_tentMap_unitIcc :
    ¬ ContinuousOn (mapXor (Dynamics.betaMap 2) Dynamics.tentMap) (Icc 0 1) :=
  not_continuousOn_betaTwo_half Dynamics.continuous_tentMap
    (by rw [Dynamics.tentMap_of_le_half le_rfl]; norm_num)

private lemma mapsTo_betaTwo_tentMap_Ico_half :
    MapsTo (mapXor (Dynamics.betaMap 2) Dynamics.tentMap) (Ico 0 (1 / 2)) (Ico 0 (1 / 2)) := by
  rintro x ⟨hx0, hx1⟩
  rw [mapXor_eq_abs_sub, betaTwo_of_lt_half hx0 hx1, Dynamics.tentMap_of_le_half hx1.le,
    sub_self, abs_zero]
  exact ⟨le_rfl, by norm_num⟩

/-- The restriction of `mapXor (Dynamics.betaMap 2) Dynamics.tentMap` to $[0, 1]$ is not
topologically transitive (since $[0, 1 / 2)$ maps to $0$). -/
theorem not_isTopologicallyTransitive_mapXor_betaTwo_tentMap_unitIcc :
    ¬ Dynamics.IsTopologicallyTransitive
      (mapsTo_mapXor_betaTwo_tentMap_unitIcc.restrict
        (mapXor (Dynamics.betaMap 2) Dynamics.tentMap) (Icc 0 1) (Icc 0 1)) :=
  not_isTopologicallyTransitive_of_invariant_subset mapsTo_mapXor_betaTwo_tentMap_unitIcc
    mapsTo_betaTwo_tentMap_Ico_half (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) (1 / 2)))
    ⟨1 / 4, by norm_num, by norm_num⟩ (fun _ hx ↦ ⟨hx.1.1.le, hx.1.2⟩)
    (isOpen_Ioo : IsOpen (Ioo (1 / 2 : ℝ) 1)) ⟨3 / 4, by norm_num, by norm_num⟩
    (disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1])

/-- `mapXor (Dynamics.betaMap 2) Dynamics.tentMap` is not topologically transitive on $[0, 1]$. -/
theorem not_isTopologicallyTransitiveOn_mapXor_betaTwo_tentMap_unitIcc :
    ¬ Dynamics.IsTopologicallyTransitiveOn
      (mapXor (Dynamics.betaMap 2) Dynamics.tentMap) (Icc 0 1) :=
  not_transOn_of_not_trans mapsTo_mapXor_betaTwo_tentMap_unitIcc
    not_isTopologicallyTransitive_mapXor_betaTwo_tentMap_unitIcc

/-- `mapXor (Dynamics.betaMap 2) Dynamics.tentMap` is not metric Devaney chaotic on $[0, 1]$. -/
theorem not_isMetricDevaneyChaoticOn_mapXor_betaTwo_tentMap :
    ¬ Dynamics.IsMetricDevaneyChaoticOn (mapXor (Dynamics.betaMap 2) Dynamics.tentMap) (Icc 0 1) :=
  not_isMetricDevaneyChaoticOn_of_not_transitive mapsTo_mapXor_betaTwo_tentMap_unitIcc
    not_isTopologicallyTransitive_mapXor_betaTwo_tentMap_unitIcc

/-! #### 3.4 Doubling map XOR inverted tent map (`D xor S`) -/

/-- `mapXor (Dynamics.betaMap 2) invertedTentMap` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_mapXor_betaTwo_invertedTentMap_unitIcc :
    MapsTo (mapXor (Dynamics.betaMap 2) invertedTentMap) (Icc 0 1) (Icc 0 1) :=
  mapsTo_mapXor_unitIcc_self mapsTo_betaTwo_unitIcc mapsTo_invertedTentMap_unitIcc

/-- `mapXor (Dynamics.betaMap 2) invertedTentMap` is not continuous on $[0, 1]$ (jump at
$x = 1$). -/
theorem not_continuousOn_mapXor_betaTwo_invertedTentMap_unitIcc :
    ¬ ContinuousOn (mapXor (Dynamics.betaMap 2) invertedTentMap) (Icc 0 1) :=
  not_continuousOn_betaTwo_one continuous_invertedTentMap
    (by rw [invertedTentMap_apply]; norm_num)

private lemma mapsTo_betaTwo_invertedTentMap_invariant :
    MapsTo (mapXor (Dynamics.betaMap 2) invertedTentMap)
      (insert 0 (insert 1 (Ico (1 / 2) 1))) (insert 0 (insert 1 (Ico (1 / 2) 1))) := by
  rintro x (rfl | rfl | hx)
  · rw [mapXor_eq_abs_sub, Dynamics.betaMap_zero, invertedTentMap_apply]
    right; left; norm_num
  · rw [mapXor_eq_abs_sub, betaTwo_one, invertedTentMap_apply]
    right; left; norm_num
  · have hS : invertedTentMap x = 2 * x - 1 := by
      rw [invertedTentMap_apply, abs_of_nonneg (by linarith [hx.1])]
    rw [mapXor_eq_abs_sub, hS, betaTwo_of_half_le_lt_one hx.1 hx.2, sub_self, abs_zero]
    left; rfl

/-- The restriction of `mapXor (Dynamics.betaMap 2) invertedTentMap` to $[0, 1]$ is not
topologically transitive (since $[1 / 2, 1)$ maps to $0$, $0 \mapsto 1$, $1 \mapsto 1$). -/
theorem not_isTopologicallyTransitive_mapXor_betaTwo_invertedTentMap_unitIcc :
    ¬ Dynamics.IsTopologicallyTransitive
      (mapsTo_mapXor_betaTwo_invertedTentMap_unitIcc.restrict
        (mapXor (Dynamics.betaMap 2) invertedTentMap) (Icc 0 1) (Icc 0 1)) :=
  not_isTopologicallyTransitive_of_invariant_subset mapsTo_mapXor_betaTwo_invertedTentMap_unitIcc
    mapsTo_betaTwo_invertedTentMap_invariant (isOpen_Ioo : IsOpen (Ioo (1 / 2 : ℝ) 1))
    ⟨3 / 4, by norm_num, by norm_num⟩ (fun _ hx ↦ Or.inr (Or.inr ⟨hx.1.1.le, hx.1.2⟩))
    (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) (1 / 2))) ⟨1 / 4, by norm_num, by norm_num⟩
    (disjoint_left.mpr fun _ hx1 hx2 ↦ by
      rcases hx1 with rfl | rfl | hx1
      · exact absurd hx2.1 (by norm_num)
      · exact absurd hx2.2 (by norm_num)
      · exact absurd hx1.1 (not_le_of_gt hx2.2))

/-- `mapXor (Dynamics.betaMap 2) invertedTentMap` is not topologically transitive on $[0, 1]$. -/
theorem not_isTopologicallyTransitiveOn_mapXor_betaTwo_invertedTentMap_unitIcc :
    ¬ Dynamics.IsTopologicallyTransitiveOn
      (mapXor (Dynamics.betaMap 2) invertedTentMap) (Icc 0 1) :=
  not_transOn_of_not_trans mapsTo_mapXor_betaTwo_invertedTentMap_unitIcc
    not_isTopologicallyTransitive_mapXor_betaTwo_invertedTentMap_unitIcc

/-- `mapXor (Dynamics.betaMap 2) invertedTentMap` is not metric Devaney chaotic on $[0, 1]$. -/
theorem not_isMetricDevaneyChaoticOn_mapXor_betaTwo_invertedTentMap :
    ¬ Dynamics.IsMetricDevaneyChaoticOn
      (mapXor (Dynamics.betaMap 2) invertedTentMap) (Icc 0 1) :=
  not_isMetricDevaneyChaoticOn_of_not_transitive mapsTo_mapXor_betaTwo_invertedTentMap_unitIcc
    not_isTopologicallyTransitive_mapXor_betaTwo_invertedTentMap_unitIcc

/-! #### 3.5 Cubic map XOR logistic map (`C xor L`) -/

/-- `mapXor cubicMap Dynamics.fullLogisticMap` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_mapXor_cubicMap_fullLogisticMap_unitIcc :
    MapsTo (mapXor cubicMap Dynamics.fullLogisticMap) (Icc 0 1) (Icc 0 1) :=
  mapsTo_mapXor_unitIcc_self mapsTo_cubicMap_unitIcc Dynamics.mapsTo_fullLogisticMap_unitInterval

/-- `mapXor cubicMap Dynamics.fullLogisticMap` is continuous on $\mathbb{R}$. -/
theorem continuous_mapXor_cubicMap_fullLogisticMap :
    Continuous (mapXor cubicMap Dynamics.fullLogisticMap) :=
  continuous_mapXor continuous_cubicMap Dynamics.continuous_fullLogisticMap

private lemma mapsTo_cubicMap_fullLogisticMap_two_fifths :
    MapsTo (mapXor cubicMap Dynamics.fullLogisticMap) (Icc 0 (2 / 5)) (Icc 0 (2 / 5)) := by
  rintro x ⟨hx0, hx25⟩
  rw [mapXor_eq_abs_sub, cubicMap_apply, Dynamics.fullLogisticMap_apply,
    show 16 * x ^ 3 - 24 * x ^ 2 + 9 * x - 4 * x * (1 - x) =
      16 * x ^ 3 - 20 * x ^ 2 + 5 * x by ring]
  refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hq : -(11 / 25 : ℝ) ≤ 16 * x ^ 2 - 20 * x + 5 := by
      have h52 : 9 / 10 ≤ 5 / 2 - 4 * x := by linarith
      have hsq : (9 / 10 : ℝ) ^ 2 ≤ (5 / 2 - 4 * x) ^ 2 := by nlinarith
      linarith
    have hmul : -(11 / 25 : ℝ) * x ≤ 16 * x ^ 3 - 20 * x ^ 2 + 5 * x := by
      nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hq)]
    linarith
  · have hsos :
        2 / 5 - (16 * x ^ 3 - 20 * x ^ 2 + 5 * x) =
          16 * (2 / 5 - x) * (x - 1 / 8) ^ 2 + (48 / 5) * (x - 21 / 128) ^ 2 + 213 / 5120 := by
      ring
    have hp1 : 0 ≤ 16 * (2 / 5 - x) * (x - 1 / 8) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
    have hp2 : 0 ≤ (48 / 5 : ℝ) * (x - 21 / 128) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    linarith

/-- The restriction of `mapXor cubicMap Dynamics.fullLogisticMap` to $[0, 1]$ is not
topologically transitive (since $[0, 2 / 5]$ is forward-invariant). -/
theorem not_isTopologicallyTransitive_mapXor_cubicMap_fullLogisticMap_unitIcc :
    ¬ Dynamics.IsTopologicallyTransitive
      (mapsTo_mapXor_cubicMap_fullLogisticMap_unitIcc.restrict
        (mapXor cubicMap Dynamics.fullLogisticMap) (Icc 0 1) (Icc 0 1)) :=
  not_isTopologicallyTransitive_of_invariant_Icc_zero
    mapsTo_mapXor_cubicMap_fullLogisticMap_unitIcc (by norm_num) (by norm_num)
    mapsTo_cubicMap_fullLogisticMap_two_fifths

/-- `mapXor cubicMap Dynamics.fullLogisticMap` is not topologically transitive on $[0, 1]$. -/
theorem not_isTopologicallyTransitiveOn_mapXor_cubicMap_fullLogisticMap_unitIcc :
    ¬ Dynamics.IsTopologicallyTransitiveOn
      (mapXor cubicMap Dynamics.fullLogisticMap) (Icc 0 1) :=
  not_transOn_of_not_trans mapsTo_mapXor_cubicMap_fullLogisticMap_unitIcc
    not_isTopologicallyTransitive_mapXor_cubicMap_fullLogisticMap_unitIcc

/-- `mapXor cubicMap Dynamics.fullLogisticMap` is not metric Devaney chaotic on $[0, 1]$. -/
theorem not_isMetricDevaneyChaoticOn_mapXor_cubicMap_fullLogisticMap :
    ¬ Dynamics.IsMetricDevaneyChaoticOn (mapXor cubicMap Dynamics.fullLogisticMap) (Icc 0 1) :=
  not_isMetricDevaneyChaoticOn_of_not_transitive mapsTo_mapXor_cubicMap_fullLogisticMap_unitIcc
    not_isTopologicallyTransitive_mapXor_cubicMap_fullLogisticMap_unitIcc

/-! #### 3.6 Cubic map XOR tent map (`C xor T`) -/

/-- `mapXor cubicMap Dynamics.tentMap` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_mapXor_cubicMap_tentMap_unitIcc :
    MapsTo (mapXor cubicMap Dynamics.tentMap) (Icc 0 1) (Icc 0 1) :=
  mapsTo_mapXor_unitIcc_self mapsTo_cubicMap_unitIcc Dynamics.mapsTo_tentMap_Icc

/-- `mapXor cubicMap Dynamics.tentMap` is continuous on $\mathbb{R}$. -/
theorem continuous_mapXor_cubicMap_tentMap : Continuous (mapXor cubicMap Dynamics.tentMap) :=
  continuous_mapXor continuous_cubicMap Dynamics.continuous_tentMap

private lemma mapsTo_cubicMap_tentMap_three_fifths :
    MapsTo (mapXor cubicMap Dynamics.tentMap) (Icc 0 (3 / 5)) (Icc 0 (3 / 5)) := by
  rintro x ⟨hx0, hx35⟩
  rw [mapXor_eq_abs_sub]
  refine ⟨abs_nonneg _, abs_le.mpr ?_⟩
  rcases le_total x (1 / 2) with hx_le | hx_ge
  · rw [cubicMap_apply, Dynamics.tentMap_of_le_half hx_le,
      show 16 * x ^ 3 - 24 * x ^ 2 + 9 * x - 2 * x =
        16 * x ^ 3 - 24 * x ^ 2 + 7 * x by ring]
    exact cubic_sub_two_mul_bounds hx0 hx_le
  · rw [cubicMap_apply, Dynamics.tentMap_of_half_le hx_ge,
      show 16 * x ^ 3 - 24 * x ^ 2 + 9 * x - 2 * (1 - x) =
        16 * (x - 1 / 2) ^ 3 - (x - 1 / 2) - 1 / 2 by ring]
    have ht : x - 1 / 2 ∈ Icc (0 : ℝ) (1 / 10) := ⟨by linarith, by linarith⟩
    have hcube0 : 0 ≤ (x - 1 / 2) ^ 3 := pow_nonneg ht.1 3
    have hcube1 : (x - 1 / 2) ^ 3 ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ ht.1 ht.2 3
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- The restriction of `mapXor cubicMap Dynamics.tentMap` to $[0, 1]$ is not topologically
transitive (since $[0, 3 / 5]$ is forward-invariant). -/
theorem not_isTopologicallyTransitive_mapXor_cubicMap_tentMap_unitIcc :
    ¬ Dynamics.IsTopologicallyTransitive
      (mapsTo_mapXor_cubicMap_tentMap_unitIcc.restrict
        (mapXor cubicMap Dynamics.tentMap) (Icc 0 1) (Icc 0 1)) :=
  not_isTopologicallyTransitive_of_invariant_Icc_zero mapsTo_mapXor_cubicMap_tentMap_unitIcc
    (by norm_num) (by norm_num) mapsTo_cubicMap_tentMap_three_fifths

/-- `mapXor cubicMap Dynamics.tentMap` is not topologically transitive on $[0, 1]$. -/
theorem not_isTopologicallyTransitiveOn_mapXor_cubicMap_tentMap_unitIcc :
    ¬ Dynamics.IsTopologicallyTransitiveOn (mapXor cubicMap Dynamics.tentMap) (Icc 0 1) :=
  not_transOn_of_not_trans mapsTo_mapXor_cubicMap_tentMap_unitIcc
    not_isTopologicallyTransitive_mapXor_cubicMap_tentMap_unitIcc

/-- `mapXor cubicMap Dynamics.tentMap` is not metric Devaney chaotic on $[0, 1]$. -/
theorem not_isMetricDevaneyChaoticOn_mapXor_cubicMap_tentMap :
    ¬ Dynamics.IsMetricDevaneyChaoticOn (mapXor cubicMap Dynamics.tentMap) (Icc 0 1) :=
  not_isMetricDevaneyChaoticOn_of_not_transitive mapsTo_mapXor_cubicMap_tentMap_unitIcc
    not_isTopologicallyTransitive_mapXor_cubicMap_tentMap_unitIcc

/-! #### 3.7 Logistic map XOR tent map (`L xor T`) -/

/-- `mapXor Dynamics.fullLogisticMap Dynamics.tentMap` maps all of $[0, 1]$ into
$[0, 1 / 4]$. -/
theorem mapsTo_mapXor_fullLogisticMap_tentMap_quarter :
    MapsTo (mapXor Dynamics.fullLogisticMap Dynamics.tentMap) (Icc 0 1) (Icc 0 (1 / 4)) := by
  rintro x ⟨hx0, hx1⟩
  rw [mapXor_eq_abs_sub, Dynamics.fullLogisticMap_apply]
  rcases le_total x (1 / 2) with hx_le | hx_ge
  · rw [Dynamics.tentMap_of_le_half hx_le,
      show 4 * x * (1 - x) - 2 * x = 2 * x * (1 - 2 * x) by ring, abs_of_nonneg (by nlinarith)]
    exact ⟨by nlinarith, by linarith [sq_nonneg (2 * x - 1 / 2)]⟩
  · rw [Dynamics.tentMap_of_half_le hx_ge,
      show 4 * x * (1 - x) - 2 * (1 - x) = 2 * (1 - x) * (2 * x - 1) by ring,
      abs_of_nonneg (by nlinarith)]
    exact ⟨by nlinarith, by linarith [sq_nonneg (2 * x - 3 / 2)]⟩

/-- `mapXor Dynamics.fullLogisticMap Dynamics.tentMap` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_mapXor_fullLogisticMap_tentMap_unitIcc :
    MapsTo (mapXor Dynamics.fullLogisticMap Dynamics.tentMap) (Icc 0 1) (Icc 0 1) :=
  mapsTo_mapXor_fullLogisticMap_tentMap_quarter.mono_right (Icc_subset_Icc_right (by norm_num))

/-- `mapXor Dynamics.fullLogisticMap Dynamics.tentMap` is continuous on $\mathbb{R}$. -/
theorem continuous_mapXor_fullLogisticMap_tentMap :
    Continuous (mapXor Dynamics.fullLogisticMap Dynamics.tentMap) :=
  continuous_mapXor Dynamics.continuous_fullLogisticMap Dynamics.continuous_tentMap

/-- The restriction of `mapXor Dynamics.fullLogisticMap Dynamics.tentMap` to $[0, 1]$ is not
topologically transitive (since $[0, 1]$ maps into $[0, 1 / 4]$). -/
theorem not_isTopologicallyTransitive_mapXor_fullLogisticMap_tentMap_unitIcc :
    ¬ Dynamics.IsTopologicallyTransitive
      (mapsTo_mapXor_fullLogisticMap_tentMap_unitIcc.restrict
        (mapXor Dynamics.fullLogisticMap Dynamics.tentMap) (Icc 0 1) (Icc 0 1)) :=
  not_isTopologicallyTransitive_of_invariant_Icc_zero
    mapsTo_mapXor_fullLogisticMap_tentMap_unitIcc (by norm_num) (by norm_num)
    (mapsTo_mapXor_fullLogisticMap_tentMap_quarter.mono_left (Icc_subset_Icc_right (by norm_num)))

/-- `mapXor Dynamics.fullLogisticMap Dynamics.tentMap` is not topologically transitive on
$[0, 1]$. -/
theorem not_isTopologicallyTransitiveOn_mapXor_fullLogisticMap_tentMap_unitIcc :
    ¬ Dynamics.IsTopologicallyTransitiveOn
      (mapXor Dynamics.fullLogisticMap Dynamics.tentMap) (Icc 0 1) :=
  not_transOn_of_not_trans mapsTo_mapXor_fullLogisticMap_tentMap_unitIcc
    not_isTopologicallyTransitive_mapXor_fullLogisticMap_tentMap_unitIcc

/-- `mapXor Dynamics.fullLogisticMap Dynamics.tentMap` is not metric Devaney chaotic on
$[0, 1]$. -/
theorem not_isMetricDevaneyChaoticOn_mapXor_fullLogisticMap_tentMap :
    ¬ Dynamics.IsMetricDevaneyChaoticOn
      (mapXor Dynamics.fullLogisticMap Dynamics.tentMap) (Icc 0 1) :=
  not_isMetricDevaneyChaoticOn_of_not_transitive mapsTo_mapXor_fullLogisticMap_tentMap_unitIcc
    not_isTopologicallyTransitive_mapXor_fullLogisticMap_tentMap_unitIcc

end NonChaoticTablePairs

end Papers.arxiv_2101_00053
