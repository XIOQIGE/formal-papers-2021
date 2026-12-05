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

public import Papers.arxiv_2103_05931.Defs
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Topology.MetricSpace.Length.Proper

/-!
# Shared Geodesic-Domain Infrastructure

This module proves the unified metric/geodesic results reused across simple polygons, polygonal
domains, and polyhedral terrains:

1. **Convex and Lipschitz-convex upper bounds (`geodesicDist_eq_dist_of_convex_subset`,
   `intrinsicEDist_le_of_lipschitz_convex`)**: inside any convex subset `C ⊆ D` (or Lipschitz image
   of a convex subset), intrinsic distance is bounded by the ambient (scaled) distance.
2. **Proper geodesic structure on compact locally-Lipschitz-intrinsic domains
   (`continuous_geodesicDist_of_finite_closed_cover`,
   `exists_geodesicCurve_of_finite_closed_cover`,
   `exists_isGeodesicProjection_of_finite_closed_cover`)**: any compact domain `D` covered by
   finitely many closed pieces on which `intrinsicEDist ≤ K · edist` (with finite pairwise
   intrinsic distances) has continuous `geodesicDist`, admits constant-speed shortest paths between
   every pair of points (via `TauCeti.isGeodesicSpace_of_properSpace`), and admits geodesic
   projections onto every nonempty compact subset `L ⊆ ↥D`.
3. **Separator intersection lemma (`exists_mem_separator_of_closed_cover`)**: every continuous
   curve between two closed sides `A, B` covering `↥D` with `A ∩ B ⊆ L` meets `L`.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2103_05931

section ConvexGeodesicBounds

/-- Upper bound on `eVariationOn` along a `C`-Lipschitz curve on `[0, 1]`. -/
private lemma eVariationOn_le_of_lipschitzOn {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ s) (γ t) ≤ K * |t - s|) :
    eVariationOn γ (Set.Icc 0 1) ≤ ENNReal.ofReal K := by
  unfold eVariationOn
  refine iSup_le fun ⟨m, u, hu_mono, hu_mem⟩ ↦ ?_
  have hreal : ∑ i ∈ Finset.range m, dist (γ (u (i + 1))) (γ (u i)) ≤ K := by
    have hstep : ∀ i ∈ Finset.range m, dist (γ (u (i + 1))) (γ (u i)) ≤ K * (u (i + 1) - u i) := by
      intro i _
      have h1 := hlip (u (i + 1)) (hu_mem (i + 1)) (u i) (hu_mem i)
      have hle : u i ≤ u (i + 1) := hu_mono (Nat.le_succ i)
      have habs : |u i - u (i + 1)| = u (i + 1) - u i := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      rwa [habs] at h1
    have hsum := Finset.sum_le_sum hstep
    rw [← Finset.mul_sum, Finset.sum_range_sub u m] at hsum
    have hdiff : u m - u 0 ≤ 1 := by linarith [(hu_mem m).2, (hu_mem 0).1]
    exact hsum.trans (by nlinarith)
  calc ∑ i ∈ Finset.range m, edist (γ (u (i + 1))) (γ (u i))
      = ∑ i ∈ Finset.range m, ENNReal.ofReal (dist (γ (u (i + 1))) (γ (u i))) := by
        refine Finset.sum_congr rfl fun i _ ↦ edist_dist _ _
    _ = ENNReal.ofReal (∑ i ∈ Finset.range m, dist (γ (u (i + 1))) (γ (u i))) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg).symm
    _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal hreal

/-- If `C` is convex in a real normed space and `f : X → Y` maps `C` into `D` with Lipschitz
constant `K ≥ 0` on `C`, then `TauCeti.intrinsicEDist` between `f z₁` and `f z₂` inside `D` is at
most `ENNReal.ofReal (K * dist z₁ z₂)`. -/
theorem intrinsicEDist_le_of_lipschitz_convex {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MetricSpace Y]
    {D : Set Y} {C : Set X} (hconv : Convex ℝ C) {f : X → Y}
    (hf_maps : ∀ z ∈ C, f z ∈ D) {K : ℝ} (hK : 0 ≤ K)
    (hf_lip : ∀ z₁ ∈ C, ∀ z₂ ∈ C, dist (f z₁) (f z₂) ≤ K * dist z₁ z₂)
    {z₁ z₂ : X} (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C)
    (p q : ↥D) (hp : p.1 = f z₁) (hq : q.1 = f z₂) :
    TauCeti.intrinsicEDist p q ≤ ENNReal.ofReal (K * dist z₁ z₂) := by
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, clamp t = t := fun t ht ↦ by
    simp only [clamp, min_eq_right ht.2, max_eq_right ht.1]
  have hline_mem : ∀ t : ℝ, AffineMap.lineMap z₁ z₂ (clamp t) ∈ C := fun t ↦
    hconv.lineMap_mem hz₁ hz₂ (hclamp_mem t)
  let γ : ℝ → ↥D := fun t ↦ ⟨f (AffineMap.lineMap z₁ z₂ (clamp t)), hf_maps _ (hline_mem t)⟩
  have hγ_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (γ s) (γ t) ≤ (K * dist z₁ z₂) * |t - s| := by
    intro s hs t ht
    change dist (f (AffineMap.lineMap z₁ z₂ (clamp s))) (f (AffineMap.lineMap z₁ z₂ (clamp t))) ≤ _
    rw [hclamp_eq s hs, hclamp_eq t ht]
    have h1 := hf_lip _ (hconv.lineMap_mem hz₁ hz₂ hs) _ (hconv.lineMap_mem hz₁ hz₂ ht)
    have h2 : dist (AffineMap.lineMap z₁ z₂ s) (AffineMap.lineMap z₁ z₂ t) =
        |t - s| * dist z₁ z₂ := by
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, dist_eq_norm]
      have hsub : ((1 - s) • z₁ + s • z₂) - ((1 - t) • z₁ + t • z₂) = (t - s) • (z₁ - z₂) := by
        module
      rw [hsub, norm_smul, Real.norm_eq_abs, dist_eq_norm]
    rw [h2] at h1
    linarith
  have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    refine ⟨ε / (K * dist z₁ z₂ + 1), by positivity, fun t ht hst ↦ ?_⟩
    have h1 := hγ_lip t ht s hs
    have h2 : |s - t| < ε / (K * dist z₁ z₂ + 1) := by
      simpa [Real.dist_eq, abs_sub_comm] using hst
    have h3 : (K * dist z₁ z₂) * |s - t| ≤ (K * dist z₁ z₂) * (ε / (K * dist z₁ z₂ + 1)) :=
      mul_le_mul_of_nonneg_left h2.le (mul_nonneg hK dist_nonneg)
    have h4 : (K * dist z₁ z₂) * (ε / (K * dist z₁ z₂ + 1)) < ε := by
      have hpos : 0 < K * dist z₁ z₂ + 1 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith
    exact h1.trans_lt (h3.trans_lt h4)
  have hγ0 : γ 0 = p := Subtype.ext (by simp [γ, clamp, hp])
  have hγ1 : γ 1 = q := Subtype.ext (by simp [γ, clamp, hq])
  have hle := TauCeti.intrinsicEDist_le_eVariationOn_Icc (zero_le_one : (0 : ℝ) ≤ 1) hγ_cont
  rw [hγ0, hγ1] at hle
  exact hle.trans (eVariationOn_le_of_lipschitzOn (mul_nonneg hK dist_nonneg) hγ_lip)

/-- Inside any convex subset `C ⊆ D` of a real normed space, the intrinsic geodesic distance equals
the ambient Euclidean distance. -/
theorem geodesicDist_eq_dist_of_convex_subset {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {D C : Set X}
    (hCD : C ⊆ D) (hconv : Convex ℝ C) {p q : ↥D} (hp : p.1 ∈ C) (hq : q.1 ∈ C) :
    TauCeti.intrinsicEDist p q = edist p q ∧ geodesicDist D p q = dist p.1 q.1 := by
  have hle := intrinsicEDist_le_of_lipschitz_convex (f := id) hconv
    (fun z hz ↦ hCD hz) zero_le_one (fun z₁ _ z₂ _ ↦ by simp) hp hq p q rfl rfl
  simp only [one_mul] at hle
  have hge := TauCeti.edist_le_intrinsicEDist p q
  have hed : ENNReal.ofReal (dist p.1 q.1) = edist p q := (edist_dist p.1 q.1).symm
  rw [hed] at hle
  have heq : TauCeti.intrinsicEDist p q = edist p q := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  rw [geodesicDist_eq_toReal, heq, ← dist_edist]
  rfl

end ConvexGeodesicBounds

section ProperGeodesicDomains

/-- Wrapper type carrying the intrinsic metric on `↥D` without a typeclass diamond on `↥D`. -/
private structure IntrinsicSub {X : Type*} (D : Set X) where
  val : ↥D

/-- Additivity of `eVariationOn` along a monotone finite sequence in `[0, 1]`. -/
private lemma sum_eVariationOn_le_of_monotone {X : Type*} [PseudoEMetricSpace X]
    {γ : ℝ → X}
    {u : ℕ → ℝ} (hu_mono : Monotone u) :
    ∀ m : ℕ, ∑ i ∈ Finset.range m, eVariationOn γ (Set.Icc (u i) (u (i + 1))) ≤
      eVariationOn γ (Set.Icc (u 0) (u m)) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsplit : eVariationOn γ (Set.Icc (u 0) (u (m + 1))) =
        eVariationOn γ (Set.Icc (u 0) (u m)) + eVariationOn γ (Set.Icc (u m) (u (m + 1))) := by
      have h1 : u 0 ≤ u m := hu_mono (Nat.zero_le m)
      have h2 : u m ≤ u (m + 1) := hu_mono (Nat.le_succ m)
      have h := eVariationOn.Icc_add_Icc γ (s := Set.univ) h1 h2 (Set.mem_univ _)
      simpa only [Set.univ_inter] using h.symm
    rw [hsplit]
    exact add_le_add ih le_rfl

/-- A finite closed cover of `D` with locally `K`-Lipschitz intrinsic distance yields a local
`K`-Lipschitz neighborhood around every point of `↥D`. -/
private lemma exists_local_intrinsic_lip {X : Type*} [MetricSpace X] {D : Set X}
    {M : ℕ} (F : Fin M → Set X) (hF_closed : ∀ i, IsClosed (F i))
    (hF_cover : D = ⋃ i, F i)
    {K : ℝ}
    (hF_lip : ∀ i, ∀ x y : ↥D, x.1 ∈ F i → y.1 ∈ F i →
      TauCeti.intrinsicEDist x y ≤ ENNReal.ofReal (K * dist x.1 y.1))
    (x : ↥D) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : ↥D, dist x.1 y.1 < r →
      TauCeti.intrinsicEDist x y ≤ ENNReal.ofReal (K * dist x.1 y.1) := by
  classical
  let bad : Finset (Fin M) := Finset.univ.filter (fun i ↦ x.1 ∉ F i)
  have hrad : ∀ i ∈ bad, ∃ r : ℝ, 0 < r ∧ Metric.ball x.1 r ⊆ (F i)ᶜ := by
    intro i hi
    have hnot : x.1 ∈ (F i)ᶜ := (Finset.mem_filter.mp hi).2
    exact Metric.isOpen_iff.mp (hF_closed i).isOpen_compl x.1 hnot
  choose rad hrad_pos hrad_sub using hrad
  by_cases hne : bad.Nonempty
  · set r : ℝ := bad.inf' hne (fun i ↦ if hi : i ∈ bad then rad i hi else 1)
    have hr_pos : 0 < r := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      simp only [hi, ↓reduceDIte]
      exact hrad_pos i hi
    refine ⟨r, hr_pos, fun y hy ↦ ?_⟩
    have hy_mem : y.1 ∈ ⋃ i, F i := hF_cover ▸ y.2
    obtain ⟨i, hi_y⟩ := Set.mem_iUnion.mp hy_mem
    have hi_x : x.1 ∈ F i := by
      by_contra hxnot
      have hibad : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxnot⟩
      have hr_le : r ≤ rad i hibad := by
        have := Finset.inf'_le (f := fun j ↦ if hj : j ∈ bad then rad j hj else 1) hibad
        simpa only [hibad, ↓reduceDIte] using this
      have hy_ball : y.1 ∈ Metric.ball x.1 (rad i hibad) := by
        rw [Metric.mem_ball, dist_comm]; exact hy.trans_le hr_le
      exact hrad_sub i hibad hy_ball hi_y
    exact hF_lip i x y hi_x hi_y
  · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
    have hy_mem : y.1 ∈ ⋃ i, F i := hF_cover ▸ y.2
    obtain ⟨i, hi_y⟩ := Set.mem_iUnion.mp hy_mem
    have hi_x : x.1 ∈ F i := by
      by_contra hxnot
      exact hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxnot⟩⟩
    exact hF_lip i x y hi_x hi_y

/-- Under a finite closed cover with locally `K`-Lipschitz intrinsic distances and finite pairwise
intrinsic distances, `geodesicDist D` is continuous on `↥D × ↥D`. -/
theorem continuous_geodesicDist_of_finite_closed_cover {X : Type*} [MetricSpace X] {D : Set X}
    {M : ℕ} (F : Fin M → Set X) (hF_closed : ∀ i, IsClosed (F i))
    (hF_cover : D = ⋃ i, F i)
    {K : ℝ} (hK : 0 ≤ K)
    (hF_lip : ∀ i, ∀ x y : ↥D, x.1 ∈ F i → y.1 ∈ F i →
      TauCeti.intrinsicEDist x y ≤ ENNReal.ofReal (K * dist x.1 y.1))
    (hfin : ∀ x y : ↥D, TauCeti.intrinsicEDist x y ≠ ⊤) :
    Continuous (fun pq : ↥D × ↥D ↦ geodesicDist D pq.1 pq.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨p, q⟩ ε hε
  obtain ⟨rp, hrp_pos, hrp⟩ := exists_local_intrinsic_lip F hF_closed hF_cover hF_lip p
  obtain ⟨rq, hrq_pos, hrq⟩ := exists_local_intrinsic_lip F hF_closed hF_cover hF_lip q
  set δ : ℝ := min (min rp rq) (ε / (2 * (K + 1)))
  have hδ_pos : 0 < δ := lt_min (lt_min hrp_pos hrq_pos) (by positivity)
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨p', q'⟩ hdist
  have hpp' : dist p.1 p'.1 < δ := by
    have : dist p' p < δ := lt_of_le_of_lt (le_max_left _ _) hdist
    change dist p'.1 p.1 < δ at this
    rwa [dist_comm] at this
  have hqq' : dist q.1 q'.1 < δ := by
    have : dist q' q < δ := lt_of_le_of_lt (le_max_right _ _) hdist
    change dist q'.1 q.1 < δ at this
    rwa [dist_comm] at this
  have hgp : geodesicDist D p p' ≤ K * dist p.1 p'.1 := by
    rw [geodesicDist_eq_toReal]
    have h1 := hrp p' (hpp'.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (mul_nonneg hK dist_nonneg)] at h2
  have hgq : geodesicDist D q q' ≤ K * dist q.1 q'.1 := by
    rw [geodesicDist_eq_toReal]
    have h1 := hrq q' (hqq'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (mul_nonneg hK dist_nonneg)] at h2
  have htri1 : geodesicDist D p' q' ≤
      geodesicDist D p' p + geodesicDist D p q + geodesicDist D q q' := by
    have h1 := geodesicDist_triangle (hfin p' p) (hfin p q')
    have h2 := geodesicDist_triangle (hfin p q) (hfin q q')
    linarith
  have htri2 : geodesicDist D p q ≤
      geodesicDist D p p' + geodesicDist D p' q' + geodesicDist D q' q := by
    have h1 := geodesicDist_triangle (hfin p p') (hfin p' q)
    have h2 := geodesicDist_triangle (hfin p' q') (hfin q' q)
    linarith
  rw [geodesicDist_comm D p' p] at htri1
  rw [geodesicDist_comm D q' q] at htri2
  have hbound : K * dist p.1 p'.1 + K * dist q.1 q'.1 < ε := by
    have h1 : δ ≤ ε / (2 * (K + 1)) := min_le_right _ _
    have h2 : K * dist p.1 p'.1 ≤ K * δ := mul_le_mul_of_nonneg_left hpp'.le hK
    have h3 : K * dist q.1 q'.1 ≤ K * δ := mul_le_mul_of_nonneg_left hqq'.le hK
    have h4 : 2 * K * δ < 2 * (K + 1) * (ε / (2 * (K + 1))) := by
      have : 2 * K * δ ≤ 2 * K * (ε / (2 * (K + 1))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hpos : 0 < ε / (2 * (K + 1)) := by positivity
      nlinarith
    have h5 : 2 * (K + 1) * (ε / (2 * (K + 1))) = ε :=
      mul_div_cancel₀ ε (by positivity)
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Existence of geodesic projections** onto any nonempty compact subset `L ⊆ ↥D` of a compact
locally-Lipschitz-intrinsic domain `D`. -/
theorem exists_isGeodesicProjection_of_finite_closed_cover {X : Type*} [MetricSpace X] {D : Set X}
    {M : ℕ} (F : Fin M → Set X) (hF_closed : ∀ i, IsClosed (F i))
    (hF_cover : D = ⋃ i, F i)
    {K : ℝ} (hK : 0 ≤ K)
    (hF_lip : ∀ i, ∀ x y : ↥D, x.1 ∈ F i → y.1 ∈ F i →
      TauCeti.intrinsicEDist x y ≤ ENNReal.ofReal (K * dist x.1 y.1))
    (hfin : ∀ x y : ↥D, TauCeti.intrinsicEDist x y ≠ ⊤)
    {L : Set ↥D} (hL_comp : IsCompact L) (hL_ne : L.Nonempty) (p : ↥D) :
    ∃ pL : ↥D, IsGeodesicProjection D L p pL := by
  have hcont := continuous_geodesicDist_of_finite_closed_cover F hF_closed hF_cover hK hF_lip hfin
  have hcont_p : Continuous (fun r : ↥D ↦ geodesicDist D p r) :=
    hcont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨pL, hpL_mem, hpL_min⟩ := hL_comp.exists_isMinOn hL_ne hcont_p.continuousOn
  exact ⟨pL, isGeodesicProjection_iff.mpr ⟨hpL_mem, fun r hr ↦ hpL_min hr⟩⟩

/-- **Existence of constant-speed shortest paths (geodesics)** between any two points of a compact
locally-Lipschitz-intrinsic domain `D`, via `TauCeti.isGeodesicSpace_of_properSpace`. -/
theorem exists_geodesicCurve_of_finite_closed_cover {X : Type*} [MetricSpace X] {D : Set X}
    (hD_comp : IsCompact D) {M : ℕ} (F : Fin M → Set X) (hF_closed : ∀ i, IsClosed (F i))
    (hF_cover : D = ⋃ i, F i)
    {K : ℝ} (hK : 0 ≤ K)
    (hF_lip : ∀ i, ∀ x y : ↥D, x.1 ∈ F i → y.1 ∈ F i →
      TauCeti.intrinsicEDist x y ≤ ENNReal.ofReal (K * dist x.1 y.1))
    (hfin : ∀ x y : ↥D, TauCeti.intrinsicEDist x y ≠ ⊤)
    (p q : ↥D) :
    ∃ γ : ℝ → ↥D,
      γ 0 = p ∧ γ 1 = q ∧ ContinuousOn γ (Set.Icc 0 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        geodesicDist D (γ s) (γ t) = |t - s| * geodesicDist D p q) ∧
      eVariationOn γ (Set.Icc 0 1) = TauCeti.intrinsicEDist p q := by
  -- Construct the intrinsic `MetricSpace` on `IntrinsicSub D`.
  let instMS : MetricSpace (IntrinsicSub D) :=
    { dist := fun a b ↦ geodesicDist D a.val b.val
      dist_self := fun a ↦ geodesicDist_self D a.val
      dist_comm := fun a b ↦ geodesicDist_comm D a.val b.val
      dist_triangle := fun a b c ↦ geodesicDist_triangle (hfin a.val b.val) (hfin b.val c.val)
      edist := fun a b ↦ TauCeti.intrinsicEDist a.val b.val
      edist_dist := fun a b ↦ by
        rw [geodesicDist_eq_toReal]
        exact (ENNReal.ofReal_toReal (hfin a.val b.val)).symm
      eq_of_dist_eq_zero := fun {a b} h0 ↦ by
        have hle := dist_le_geodesicDist (hfin a.val b.val)
        have hd0 : dist a.val.1 b.val.1 = 0 := le_antisymm (hle.trans_eq h0) dist_nonneg
        cases a; cases b
        congr 1
        exact Subtype.ext (dist_eq_zero.mp hd0) }
  let _ : MetricSpace (IntrinsicSub D) := instMS
  -- `IntrinsicSub.mk : ↥D → IntrinsicSub D` is continuous (local `K`-Lipschitz).
  have hmk_cont : Continuous (IntrinsicSub.mk : ↥D → IntrinsicSub D) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨r, hr_pos, hr⟩ := exists_local_intrinsic_lip F hF_closed hF_cover hF_lip x
    refine ⟨min r (ε / (K + 1)), lt_min hr_pos (by positivity), fun y hy ↦ ?_⟩
    have hy' : dist x.1 y.1 < min r (ε / (K + 1)) := by
      change dist y.1 x.1 < _ at hy
      rwa [dist_comm] at hy
    have h1 := hr y (hy'.trans_le (min_le_left _ _))
    have h2 : geodesicDist D x y ≤ K * dist x.1 y.1 := by
      rw [geodesicDist_eq_toReal]
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (mul_nonneg hK dist_nonneg)] at this
    have h3 : K * dist x.1 y.1 < ε := by
      have hlt : dist x.1 y.1 < ε / (K + 1) := hy'.trans_le (min_le_right _ _)
      have hle : K * dist x.1 y.1 ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hlt.le hK
      have hlt2 : K * (ε / (K + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      exact hle.trans_lt hlt2
    change geodesicDist D y x < ε
    rw [geodesicDist_comm]
    exact h2.trans_lt h3
  -- `IntrinsicSub.val : IntrinsicSub D → ↥D` is `1`-Lipschitz, hence continuous.
  have hval_cont : Continuous (IntrinsicSub.val : IntrinsicSub D → ↥D) := by
    rw [Metric.continuous_iff]
    intro a ε hε
    refine ⟨ε, hε, fun b hb ↦ ?_⟩
    exact (dist_le_geodesicDist (hfin b.val a.val)).trans_lt hb
  -- Compactness of `↥D` transfers to `IntrinsicSub D`, giving `ProperSpace`.
  have : CompactSpace ↥D := isCompact_iff_compactSpace.mp hD_comp
  have : CompactSpace (IntrinsicSub D) := by
    rw [← isCompact_univ_iff]
    have hsurj : Set.range (IntrinsicSub.mk : ↥D → IntrinsicSub D) = Set.univ :=
      Set.range_eq_univ.mpr fun ⟨x⟩ ↦ ⟨x, rfl⟩
    rw [← hsurj]
    exact isCompact_range hmk_cont
  -- `IntrinsicSub D` is a length space!
  have : TauCeti.IsLengthSpace (IntrinsicSub D) := by
    apply TauCeti.IsLengthSpace.of_exists_eVariationOn_lt
    intro a b c hlt
    have hlt' : TauCeti.intrinsicEDist a.val b.val < c := hlt
    rw [TauCeti.intrinsicEDist_eq_iInf_isCurveJoining, iInf_lt_iff] at hlt'
    obtain ⟨γ, hγ⟩ := hlt'
    rw [iInf_lt_iff] at hγ
    obtain ⟨hγ_join, hγ_var⟩ := hγ
    refine ⟨IntrinsicSub.mk ∘ γ, ⟨hmk_cont.comp_continuousOn hγ_join.continuousOn,
      by simp [hγ_join.source], by simp [hγ_join.target]⟩, ?_⟩
    have hvar_le : eVariationOn (IntrinsicSub.mk ∘ γ) (Set.Icc 0 1) ≤
        eVariationOn γ (Set.Icc 0 1) := by
      unfold eVariationOn
      refine iSup_le fun ⟨m, u, hu_mono, hu_mem⟩ ↦ ?_
      calc ∑ i ∈ Finset.range m, edist (IntrinsicSub.mk (γ (u (i + 1))))
              (IntrinsicSub.mk (γ (u i)))
          = ∑ i ∈ Finset.range m, TauCeti.intrinsicEDist (γ (u i)) (γ (u (i + 1))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact TauCeti.intrinsicEDist_comm _ _
        _ ≤ ∑ i ∈ Finset.range m, eVariationOn γ (Set.Icc (u i) (u (i + 1))) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact TauCeti.intrinsicEDist_le_eVariationOn_Icc (hu_mono (Nat.le_succ i))
              (hγ_join.continuousOn.mono (Set.Icc_subset_Icc (hu_mem i).1 (hu_mem (i + 1)).2))
        _ ≤ eVariationOn γ (Set.Icc (u 0) (u m)) :=
            sum_eVariationOn_le_of_monotone hu_mono m
        _ ≤ eVariationOn γ (Set.Icc 0 1) :=
            eVariationOn.mono _ (Set.Icc_subset_Icc (hu_mem 0).1 (hu_mem m).2)
    exact hvar_le.trans_lt hγ_var
  -- Apply `TauCeti.isGeodesicSpace_of_properSpace`!
  have : TauCeti.IsGeodesicSpace (IntrinsicSub D) := TauCeti.isGeodesicSpace_of_properSpace
  obtain ⟨γ_int, hgeo⟩ :=
    TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (⟨p⟩ : IntrinsicSub D) ⟨q⟩
  let γ : ℝ → ↥D := fun t ↦ (γ_int t).val
  have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := hval_cont.comp_continuousOn hgeo.continuousOn
  have hγ0 : γ 0 = p := congrArg IntrinsicSub.val hgeo.source
  have hγ1 : γ 1 = q := congrArg IntrinsicSub.val hgeo.target
  have hvar_eq : eVariationOn γ (Set.Icc 0 1) = TauCeti.intrinsicEDist p q := by
    have hle1 : eVariationOn γ (Set.Icc 0 1) ≤ eVariationOn γ_int (Set.Icc 0 1) := by
      unfold eVariationOn
      refine iSup_le fun p' ↦ le_iSup_of_le p' ?_
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact TauCeti.edist_le_intrinsicEDist _ _
    have hge1 : TauCeti.intrinsicEDist p q ≤ eVariationOn γ (Set.Icc 0 1) := by
      have := TauCeti.intrinsicEDist_le_eVariationOn_Icc (zero_le_one : (0 : ℝ) ≤ 1) hγ_cont
      rwa [hγ0, hγ1] at this
    exact le_antisymm (hle1.trans_eq hgeo.eVariationOn_eq) hge1
  refine ⟨γ, hγ0, hγ1, hγ_cont, fun s hs t ht ↦ ?_, hvar_eq⟩
  change dist (γ_int s) (γ_int t) = |t - s| * dist (⟨p⟩ : IntrinsicSub D) ⟨q⟩
  simpa [abs_sub_comm] using hgeo.dist_eq s hs t ht

/-- **Path-separator intersection lemma**: if two closed sets `A, B` cover `↥D` with `A ∩ B ⊆ L`,
then every continuous curve `γ : ℝ → ↥D` on `[0, 1]` from `p ∈ A` to `q ∈ B` intersects `L`. -/
theorem exists_mem_separator_of_closed_cover {X : Type*} [TopologicalSpace X] {D : Set X}
    {A B L : Set ↥D} (hA : IsClosed A) (hB : IsClosed B)
    (hcover : A ∪ B = Set.univ) (hinter : A ∩ B ⊆ L)
    {γ : ℝ → ↥D} (hγ : ContinuousOn γ (Set.Icc 0 1))
    (hp : γ 0 ∈ A) (hq : γ 1 ∈ B) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ L := by
  let S₁ : Set ↥(Set.Icc (0 : ℝ) 1) := (fun t ↦ γ t.1) ⁻¹' A
  let S₂ : Set ↥(Set.Icc (0 : ℝ) 1) := (fun t ↦ γ t.1) ⁻¹' B
  have hcont : Continuous (fun t : ↥(Set.Icc (0 : ℝ) 1) ↦ γ t.1) :=
    continuousOn_iff_continuous_domRestrict.mp hγ
  have hS₁_closed : IsClosed S₁ := hA.preimage hcont
  have hS₂_closed : IsClosed S₂ := hB.preimage hcont
  have hS₁_ne : S₁.Nonempty := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, hp⟩
  have hS₂_ne : S₂.Nonempty := ⟨⟨1, Set.right_mem_Icc.mpr zero_le_one⟩, hq⟩
  have hunion : S₁ ∪ S₂ = Set.univ := by
    ext t
    simp only [S₁, S₂, Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
    have : γ t.1 ∈ A ∪ B := hcover.symm ▸ Set.mem_univ _
    exact this
  have hconn : IsConnected (Set.univ : Set ↥(Set.Icc (0 : ℝ) 1)) := by
    have : ConnectedSpace ↥(Set.Icc (0 : ℝ) 1) :=
      Subtype.connectedSpace ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, isPreconnected_Icc⟩
    exact isConnected_univ
  by_contra hnone
  push Not at hnone
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact hnone t.1 t.2 (hinter ⟨ht1, ht2⟩)
  have hclopen : IsClopen S₁ := by
    refine ⟨hS₁_closed, ?_⟩
    have : S₁ = S₂ᶜ := by
      ext t
      constructor
      · intro h1 h2; exact Set.disjoint_left.mp hdisj h1 h2
      · intro hnot2
        have : t ∈ S₁ ∪ S₂ := hunion.symm ▸ Set.mem_univ t
        exact this.resolve_right hnot2
    rw [this]
    exact hS₂_closed.isOpen_compl
  have heq_univ : S₁ = Set.univ :=
    isClopen_iff.mp hclopen |>.resolve_left hS₁_ne.ne_empty
  obtain ⟨t₂, ht₂⟩ := hS₂_ne
  exact Set.disjoint_left.mp hdisj (heq_univ.symm ▸ Set.mem_univ t₂) ht₂

end ProperGeodesicDomains

end Papers.arxiv_2103_05931
