module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Limitations on Realistic
   Hyperbolic Graph Drawing", arXiv:2108.07441, https://arxiv.org/abs/2108.07441. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07441.Defs
public import Papers.arxiv_2108_07441.PlanarTriangleGeo
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import PaperLib.Topology.JordanCurve.Enclosure
import Papers.arxiv_2108_07441.ParabolicBridge
import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import PaperLib.Topology.JordanCurve.PlanarGraph.Models
import PaperLib.Topology.Path.Arc
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Maximal Planarity of the Nested Triangles Graph and Triangle Jordan Curves

This module proves that the Jordan interior and filled hull of a non-collinear Euclidean triangle
coincide with `openTriangle` and `convexHull`, proves that `nestedTrianglesGraph k` (`k ≥ 1`) is
maximal planar (`isMaximalPlanarGraph_nestedTrianglesGraph`), and provides ring-curve helpers.
-/

open scoped UpperHalfPlane Real
open UpperHalfPlane MeasureTheory

namespace Papers.arxiv_2108_07441

public section

noncomputable section

/-! ### 1. Jordan Interior and Filled Hull of a Non-Collinear Euclidean Triangle -/

/-- The Jordan interior of a non-collinear Euclidean triangle boundary
`segment a b ∪ segment b c ∪ segment c a` equals `openTriangle a b c`, and its filled hull equals
`convexHull ℝ {a, b, c}`. -/
theorem jordanInside_and_filledHull_triangle {a b c : ℂ}
    (hcr : SimpleGraph.cross2D (b - a) (c - a) ≠ 0)
    (hJ : TauCeti.IsJordanCurve (segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a)) :
    TauCeti.jordanInside (segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a) =
      openTriangle a b c ∧
    TauCeti.filledHull (segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a) =
      convexHull ℝ ({a, b, c} : Set ℂ) := by
  let T : Set ℂ := segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a
  let K : Set ℂ := convexHull ℝ ({a, b, c} : Set ℂ)
  let O : Set ℂ := openTriangle a b c
  have hT_sub_K : T ⊆ K := by
    rintro z ((hz | hz) | hz)
    · exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hz
    · exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hz
    · exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) hz
  -- `O` is disjoint from `T` because `cross2D` vanishes on `T` and is strictly positive on `O`.
  have hO_disj_T : Disjoint O T := by
    rw [Set.disjoint_left]
    intro z hzO hzT
    have hO_cr := (mem_openTriangle_iff_cross2D hcr).mp hzO
    rcases hzT with (⟨r, s, _, _, hrs, rfl⟩ | ⟨r, s, _, _, hrs, rfl⟩) | ⟨r, s, _, _, hrs, rfl⟩
    · have hd : r • a + s • b - a = s • (b - a) := by
        calc r • a + s • b - a = r • a + s • b - (r + s) • a := by rw [hrs, one_smul]
          _ = s • (b - a) := by module
      have h0 : SimpleGraph.cross2D (b - a) (r • a + s • b - a) = 0 := by
        rw [hd, SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero]
      rw [h0, zero_div] at hO_cr; linarith
    · have h1 : SimpleGraph.cross2D (r • b + s • c - a) (c - a) /
          SimpleGraph.cross2D (b - a) (c - a) = r := by
        have hcr_eq : SimpleGraph.cross2D (r • b + s • c - a) (c - a) =
            r * SimpleGraph.cross2D (b - a) (c - a) := by
          have : r • b + s • c - a = r • (b - a) + s • (c - a) := by
            calc r • b + s • c - a = r • b + s • c - (r + s) • a := by rw [hrs, one_smul]
              _ = r • (b - a) + s • (c - a) := by module
          rw [this, SimpleGraph.cross2D_add_left, SimpleGraph.cross2D_smul_left,
            SimpleGraph.cross2D_smul_left, SimpleGraph.cross2D_self, mul_zero, add_zero]
        rw [hcr_eq, mul_div_cancel_right₀ _ hcr]
      have h2 : SimpleGraph.cross2D (b - a) (r • b + s • c - a) /
          SimpleGraph.cross2D (b - a) (c - a) = s := by
        have hcr_eq : SimpleGraph.cross2D (b - a) (r • b + s • c - a) =
            s * SimpleGraph.cross2D (b - a) (c - a) := by
          have : r • b + s • c - a = r • (b - a) + s • (c - a) := by
            calc r • b + s • c - a = r • b + s • c - (r + s) • a := by rw [hrs, one_smul]
              _ = r • (b - a) + s • (c - a) := by module
          rw [this, SimpleGraph.cross2D_add_right, SimpleGraph.cross2D_smul_right,
            SimpleGraph.cross2D_smul_right, SimpleGraph.cross2D_self, mul_zero, zero_add]
        rw [hcr_eq, mul_div_cancel_right₀ _ hcr]
      linarith
    · have hd : r • c + s • a - a = r • (c - a) := by
        calc r • c + s • a - a = r • c + s • a - (r + s) • a := by rw [hrs, one_smul]
          _ = r • (c - a) := by module
      have h0 : SimpleGraph.cross2D (r • c + s • a - a) (c - a) = 0 := by
        rw [hd, SimpleGraph.cross2D_smul_left, SimpleGraph.cross2D_self, mul_zero]
      rw [h0, zero_div] at hO_cr; linarith
  -- `Kᶜ` is preconnected (in fact path-connected via radial rays from centroid `o ∈ O`).
  have hK_comp : IsCompact K := Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)
  have hKc_pre : IsPreconnected Kᶜ := by
    obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
    set R : ℝ := max R₀ 0 + 1
    have hR_pos : 0 < R := by positivity
    have hball_sub_Kc : (Metric.closedBall (0 : ℂ) R)ᶜ ⊆ Kᶜ := fun z hz hK ↦ by
      have h1 : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR₀ hK
      have h2 : R < ‖z‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      dsimp only [R] at h2; linarith [le_max_left R₀ 0]
    set o : ℂ := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
    have ho_K : o ∈ K := openTriangle_subset_convexHull a b c
      (mem_openTriangle_iff.mpr ⟨1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num,
        by dsimp only [o]; module⟩)
    have hz_inf_ball : ((R + 1 : ℝ) : ℂ) ∈ (Metric.closedBall (0 : ℂ) R)ᶜ := by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith : 0 < R + 1), not_le]; linarith
    suffices hpc : IsPathConnected Kᶜ from hpc.isConnected.isPreconnected
    refine ⟨((R + 1 : ℝ) : ℂ), hball_sub_Kc hz_inf_ball, fun z₂ hz₂ ↦ ?_⟩
    -- Radial ray from `z₂` out past `closedBall 0 R`, then arc outside `closedBall 0 R`.
    have hzo : z₂ ≠ o := fun h ↦ hz₂ (h ▸ ho_K)
    have hnorm_pos : 0 < ‖z₂ - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzo)
    set tM : ℝ := max 1 ((R + ‖o‖ + 1) / ‖z₂ - o‖)
    set w₂ : ℂ := o + tM • (z₂ - o)
    have hw2_out : w₂ ∈ (Metric.closedBall (0 : ℂ) R)ᶜ := by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
      have h1 : ‖w₂ - o‖ = tM * ‖z₂ - o‖ := by
        dsimp only [w₂]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by dsimp only [tM]; linarith [le_max_left (1 : ℝ) ((R + ‖o‖ +
            1) / ‖z₂ - o‖)])]
      have h2 : R + ‖o‖ + 1 ≤ tM * ‖z₂ - o‖ := by
        have := le_max_right (1 : ℝ) ((R + ‖o‖ + 1) / ‖z₂ - o‖)
        have hmul := mul_le_mul_of_nonneg_right this hnorm_pos.le
        rwa [div_mul_cancel₀ _ hnorm_pos.ne'] at hmul
      linarith [norm_sub_le w₂ o]
    have hJray : JoinedIn Kᶜ z₂ w₂ := by
      refine ⟨_root_.Path.segment z₂ w₂, fun t ↦ ?_⟩
      simp only [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
      set lam : ℝ := (1 - (t : ℝ)) + (t : ℝ) * tM
      have htM1 : 1 ≤ tM := le_max_left _ _
      have hlam1 : 1 ≤ lam := by dsimp only [lam]; nlinarith [t.2.1, t.2.2]
      have hpt : (1 - (t : ℝ)) • z₂ + (t : ℝ) • w₂ = o + lam • (z₂ - o) := by
        dsimp only [w₂, lam]; rw [smul_add, smul_smul]; module
      rw [hpt]
      intro hmemK
      have hz_eq : z₂ = (1 - 1 / lam) • o + (1 / lam) • (o + lam • (z₂ - o)) := by
        have hne : lam ≠ 0 := by linarith
        calc z₂ = o + (1 : ℝ) • (z₂ - o) := by simp
          _ = o + ((1 / lam) * lam) • (z₂ - o) := by rw [one_div_mul_cancel hne]
          _ = _ := by rw [smul_add, smul_smul]; module
      exact hz₂ (hz_eq ▸ (convex_convexHull ℝ _) ho_K hmemK
        (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hlam1)) (by positivity) (by ring))
    have houter : JoinedIn (Metric.closedBall (0 : ℂ) R)ᶜ ((R + 1 : ℝ) : ℂ) w₂ := by
      set M : ℝ := max (R + 1) ‖w₂‖ + 1
      have hM_gt : R < M := by dsimp only [M]; linarith [le_max_left (R + 1) ‖w₂‖]
      have hw2_pos : 0 < ‖w₂‖ :=
        lt_trans hR_pos (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw2_out)
      set u₁ : ℂ := ((M : ℝ) : ℂ)
      set u₂ : ℂ := (M / ‖w₂‖) • w₂
      have hJ1 : JoinedIn (Metric.closedBall (0 : ℂ) R)ᶜ ((R + 1 : ℝ) : ℂ) u₁ := by
        refine ⟨_root_.Path.segment ((R + 1 : ℝ) : ℂ) u₁, fun t ↦ ?_⟩
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
          _root_.Path.segment_apply, AffineMap.lineMap_apply_module, Complex.real_smul, u₁]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
          Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by nlinarith [t.2.1, t.2.2, hR_pos, hM_gt])]
        nlinarith [t.2.1, t.2.2, le_max_left (R + 1) ‖w₂‖]
      have hJ2 : JoinedIn (Metric.closedBall (0 : ℂ) R)ᶜ u₁ u₂ := by
        refine ⟨{ toFun := fun t ↦ (M : ℂ) * Complex.exp
                    ((((t : ℝ) * w₂.arg : ℝ) : ℂ) * Complex.I)
                  continuous_toFun := by fun_prop
                  source' := by simp [u₁]
                  target' := by
                    simp only [Set.Icc.coe_one, one_mul, u₂, Complex.real_smul]
                    conv_rhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I w₂]
                    rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hw2_pos.ne'] },
                fun t ↦ ?_⟩
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
          Path.coe_mk_mk, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (hR_pos.trans hM_gt)]
        exact hM_gt
      have hJ3 : JoinedIn (Metric.closedBall (0 : ℂ) R)ᶜ u₂ w₂ := by
        refine JoinedIn.symm ⟨_root_.Path.segment w₂ u₂, fun t ↦ ?_⟩
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
          _root_.Path.segment_apply, AffineMap.lineMap_apply_module]
        have heq : (1 - (t : ℝ)) • w₂ + (t : ℝ) • u₂ =
            ((1 - (t : ℝ)) + (t : ℝ) * (M / ‖w₂‖)) • w₂ := by
          dsimp only [u₂]; rw [smul_smul]; module
        rw [heq, norm_smul, Real.norm_eq_abs]
        have h1 : 1 ≤ M / ‖w₂‖ :=
          (one_le_div hw2_pos).mpr (by dsimp only [M]; linarith [le_max_right (R + 1) ‖w₂‖])
        have hge1 : 1 ≤ (1 - (t : ℝ)) + (t : ℝ) * (M / ‖w₂‖) := by nlinarith [t.2.1, t.2.2]
        rw [abs_of_pos (by linarith)]
        have hgtR : R < ‖w₂‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw2_out
        nlinarith
      exact (hJ1.trans hJ2).trans hJ3
    exact (houter.mono hball_sub_Kc).trans hJray.symm
  -- Since `Kᶜ` is unbounded and disjoint from `T`, `Kᶜ ⊆ jordanOutside T`.
  have hKc_sub_out : Kᶜ ⊆ TauCeti.jordanOutside T := by
    have hdisj : Disjoint Kᶜ T := Set.disjoint_left.mpr (fun _ hz hT ↦ hz (hT_sub_K hT))
    rcases hJ.subset_jordanInside_or_jordanOutside hKc_pre hdisj with hin | hout
    · exfalso
      obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
      obtain ⟨R₁, hR₁⟩ := hJ.isJordanDomain_jordanInside.isBounded.subset_closedBall (0 : ℂ)
      set R : ℝ := max (max R₀ R₁) 0 + 2
      have hmemKc : ((R : ℝ) : ℂ) ∈ Kᶜ := by
        intro hK
        have := hR₀ hK
        simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
          Real.norm_eq_abs] at this
        have hR0 : 0 ≤ R := by dsimp only [R]; linarith [le_max_right (max R₀ R₁) 0]
        rw [abs_of_nonneg hR0] at this
        dsimp only [R] at this; linarith [le_max_left R₀ R₁, le_max_left (max R₀ R₁) 0]
      have hmemIn := hR₁ (hin hmemKc)
      simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_eq_abs] at hmemIn
      have hR0 : 0 ≤ R := by dsimp only [R]; linarith [le_max_right (max R₀ R₁) 0]
      rw [abs_of_nonneg hR0] at hmemIn
      dsimp only [R] at hmemIn; linarith [le_max_right R₀ R₁, le_max_left (max R₀ R₁) 0]
    · exact hout
  -- `O` is connected and disjoint from `T`, so `O ⊆ jordanInside T ∨ O ⊆ jordanOutside T`.
  -- If `O ⊆ jordanOutside T`, then `Tᶜ = O ∪ Kᶜ ⊆ jordanOutside T`, contradicting `jordanInside T ≠
  -- ∅`.
  have hTc_eq : Tᶜ ⊆ O ∪ Kᶜ := by
    intro z hzT
    by_cases hzK : z ∈ K
    · by_cases hzO : z ∈ O
      · exact Or.inl hzO
      · exact absurd (convexHull_sdiff_openTriangle_subset a b c ⟨hzK, hzO⟩) hzT
    · exact Or.inr hzK
  have hO_sub_in : O ⊆ TauCeti.jordanInside T := by
    rcases hJ.subset_jordanInside_or_jordanOutside (isConnected_openTriangle a b c).isPreconnected
        hO_disj_T with hin | hout
    · exact hin
    · exfalso
      obtain ⟨z₀, hz₀⟩ := hJ.isJordanDomain_jordanInside.nonempty
      have hz₀_Tc : z₀ ∈ Tᶜ := (TauCeti.disjoint_jordanInside_self T).notMem_of_mem_left hz₀
      have hz₀_out : z₀ ∈ TauCeti.jordanOutside T :=
        (Set.union_subset hout hKc_sub_out) (hTc_eq hz₀_Tc)
      exact (TauCeti.disjoint_jordanInside_jordanOutside T).notMem_of_mem_left hz₀ hz₀_out
  have hJ_in : TauCeti.jordanInside T = O := by
    apply Set.Subset.antisymm _ hO_sub_in
    intro z hz
    have hz_Tc : z ∈ Tᶜ := (TauCeti.disjoint_jordanInside_self T).notMem_of_mem_left hz
    rcases hTc_eq hz_Tc with hzO | hzKc
    · exact hzO
    · exact absurd (hKc_sub_out hzKc)
        ((TauCeti.disjoint_jordanInside_jordanOutside T).notMem_of_mem_left hz)
  refine ⟨hJ_in, ?_⟩
  rw [← TauCeti.jordanInside_union_self T, hJ_in]
  apply Set.Subset.antisymm (Set.union_subset (openTriangle_subset_convexHull a b c) hT_sub_K)
  intro z hzK
  by_cases hzO : z ∈ O
  · exact Or.inl hzO
  · exact Or.inr (convexHull_sdiff_openTriangle_subset a b c ⟨hzK, hzO⟩)

/-! ### 2. `nestedTrianglesGraph k` Is Maximal Planar (`k ≥ 1`) -/

/-- Three unit-gauge rays for the canonical concentric straight-line drawing of
`nestedTrianglesGraph k`. -/
private def nestedRay : Fin 3 → ℂ
  | ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨1, _⟩ => ⟨-1, 1⟩
  | ⟨2, _⟩ => ⟨-1, -1⟩

/-- Concentric straight-line placement of `nestedTrianglesGraph k` on the triangles
`(i + 1) • conv{d₀, d₁, d₂}`. -/
private def nestedDrawingPos {k : ℕ} (v : Fin k × Fin 3) : ℂ :=
  ((v.1.val + 1 : ℕ) : ℝ) • nestedRay v.2

/-- Minkowski gauge of `conv{d₀, d₁, d₂}`: equals `r` on every point of the scaled triangle
`r • ∂conv{d₀, d₁, d₂}`. -/
private def triGauge (z : ℂ) : ℝ :=
  max (z.re + 2 * z.im) (max (-z.re) (z.re - 2 * z.im))

private theorem triGauge_smul_add (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (j : Fin 3) :
    triGauge (r • nestedRay j + s • nestedRay (j + 1)) = r + s := by
  fin_cases j <;>
    (dsimp only
     simp only [triGauge, nestedRay, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd,
      Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero, mul_zero, mul_one,
      mul_neg]
     apply le_antisymm
     · exact max_le (by linarith) (max_le (by linarith) (by linarith))
     · first
       | exact le_trans (by linarith) (le_max_left _ _)
       | exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
       | exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _)))

/-- Sector membership classification for `r • d_j + s • d_{j+1}` with `r > 0, s > 0`:
points in different open sectors have disjoint signs of `(z.im, z.re + z.im, z.re - z.im)`. -/
private theorem nested_open_sector_signs {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (j : Fin 3) :
    let z := r • nestedRay j + s • nestedRay (j + 1)
    (j = 0 → 0 < z.im ∧ 0 < z.re + z.im) ∧
    (j = 1 → z.re + z.im < 0 ∧ z.re - z.im < 0) ∧
    (j = 2 → z.im < 0 ∧ 0 < z.re - z.im) := by
  fin_cases j <;>
    (dsimp only; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> try (exfalso; exact absurd h (by decide))
     simp [nestedRay, Complex.real_smul]; constructor <;> linarith)

/-- Ray membership classification for `r • d_j` with `r > 0`. -/
private theorem nested_ray_signs {r : ℝ} (hr : 0 < r) (j : Fin 3) :
    let z := r • nestedRay j
    (j = 0 → z.im = 0 ∧ 0 < z.re) ∧
    (j = 1 → 0 < z.im ∧ z.re + z.im = 0) ∧
    (j = 2 → z.im < 0 ∧ z.re - z.im = 0) := by
  fin_cases j <;>
    (dsimp only; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> try (exfalso; exact absurd h (by decide))
     simp [nestedRay, Complex.real_smul]; linarith)

private theorem nestedDrawingPos_injective (k : ℕ) :
    Function.Injective (nestedDrawingPos (k := k)) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hg : triGauge (nestedDrawingPos (i₁, j₁)) = triGauge (nestedDrawingPos (i₂, j₂)) :=
    congrArg triGauge h
  have hg_val : ∀ v : Fin k × Fin 3, triGauge (nestedDrawingPos v) = ((v.1.val + 1 : ℕ) : ℝ) := by
    intro ⟨i, j⟩
    have := triGauge_smul_add ((i.val + 1 : ℕ) : ℝ) 0 (Nat.cast_nonneg _) le_rfl j
    simpa [nestedDrawingPos] using this
  rw [hg_val, hg_val] at hg
  have hi_nat : i₁.val + 1 = i₂.val + 1 := Nat.cast_injective hg
  have hi : i₁ = i₂ := Fin.ext (by omega)
  subst hi
  have hr : (0 : ℝ) < ((i₁.val + 1 : ℕ) : ℝ) := by positivity
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  fin_cases j₁ <;> fin_cases j₂ <;> try rfl
  all_goals
    dsimp only at hre him
    simp only [nestedDrawingPos, nestedRay, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero, mul_zero, mul_one,
      mul_neg] at hre him
    linarith

/-- Explicit Euclidean straight-line planar drawing of `nestedTrianglesGraph k`. -/
private theorem isPlanarDrawing_nestedTrianglesGraph (k : ℕ) :
    (nestedTrianglesGraph k).IsPlanarDrawing (nestedDrawingPos (k := k))
      (fun u v _ ↦ _root_.Path.segment (nestedDrawingPos u) (nestedDrawingPos v)) := by
  rw [SimpleGraph.isPlanarDrawing_iff]
  have hinj := nestedDrawingPos_injective k
  -- Helper: classify any point `z ∈ openSegment (nestedDrawingPos u) (nestedDrawingPos v)` for an
  -- edge.
  have hedge_info : ∀ {u v : Fin k × Fin 3} (huv : (nestedTrianglesGraph k).Adj u v)
      {t : ℝ}, 0 < t → t < 1 →
      let z := (1 - t) • nestedDrawingPos u + t • nestedDrawingPos v
      (u.1 = v.1 ∧ triGauge z = ((u.1.val + 1 : ℕ) : ℝ) ∧
        ∃ j : Fin 3, ({u.2, v.2} : Set (Fin 3)) = {j, j + 1} ∧
          ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ z = a • nestedRay j + b • nestedRay (j + 1)) ∨
      (∃ i : ℕ, ((i + 1 : ℕ) : ℝ) < triGauge z ∧ triGauge z < ((i + 2 : ℕ) : ℝ) ∧
        ((u.1.val = i ∧ v.1.val = i + 1) ∨ (v.1.val = i ∧ u.1.val = i + 1)) ∧
        ((u.2 = v.2 ∧ ∃ a : ℝ, 0 < a ∧ z = a • nestedRay u.2) ∨
         (u.2 ≠ v.2 ∧ ∃ j : Fin 3, ({u.2, v.2} : Set (Fin 3)) = {j, j + 1} ∧
           ((u.1.val = i ∧ u.2 = j ∧ v.2 = j + 1) ∨ (v.1.val = i ∧ v.2 = j ∧ u.2 = j + 1)) ∧
           ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ z = a • nestedRay j + b • nestedRay (j + 1)))) := by
    intro u v huv t ht0 ht1
    dsimp only
    rcases nestedTrianglesGraph_adj.mp huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have hpair : ∃ j : Fin 3, (u.2 = j ∧ v.2 = j + 1) ∨ (u.2 = j + 1 ∧ v.2 = j) := by
        obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v
        dsimp only at h2 ⊢
        fin_cases u2 <;> fin_cases v2 <;> try contradiction
        · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
      rcases hpair with ⟨j, ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩⟩
      · have hr : (0 : ℝ) < ((u.1.val + 1 : ℕ) : ℝ) := by positivity
        have hz : (1 - t) • nestedDrawingPos u + t • nestedDrawingPos v =
            ((1 - t) * ((u.1.val + 1 : ℕ) : ℝ)) • nestedRay j +
              (t * ((u.1.val + 1 : ℕ) : ℝ)) • nestedRay (j + 1) := by
          simp only [nestedDrawingPos, h1, hu2, hv2, smul_smul]
        rw [hz, triGauge_smul_add _ _ (by nlinarith) (by nlinarith)]
        refine ⟨h1, by ring, j, by simp [hu2, hv2], (1 - t) * ((u.1.val + 1 : ℕ) : ℝ),
          t * ((u.1.val + 1 : ℕ) : ℝ), by nlinarith, by nlinarith, rfl⟩
      · have hr : (0 : ℝ) < ((u.1.val + 1 : ℕ) : ℝ) := by positivity
        have hz : (1 - t) • nestedDrawingPos u + t • nestedDrawingPos v =
            (t * ((u.1.val + 1 : ℕ) : ℝ)) • nestedRay j +
              ((1 - t) * ((u.1.val + 1 : ℕ) : ℝ)) • nestedRay (j + 1) := by
          simp only [nestedDrawingPos, h1, hu2, hv2, smul_smul, add_comm]
        rw [hz, triGauge_smul_add _ _ (by nlinarith) (by nlinarith)]
        refine ⟨h1, by ring, j, by rw [hu2, hv2, Set.pair_comm], t * ((u.1.val + 1 : ℕ) : ℝ),
          (1 - t) * ((u.1.val + 1 : ℕ) : ℝ), by nlinarith, by nlinarith, rfl⟩
    · right
      refine ⟨u.1.val, ?_, ?_, Or.inl ⟨rfl, h1.symm⟩, ?_⟩
      · rcases h2 with hv2 | hv2
        · have hz : (1 - t) • nestedDrawingPos u + t • nestedDrawingPos v =
              (((1 - t) * ((u.1.val + 1 : ℕ) : ℝ) + t * ((v.1.val + 1 : ℕ) : ℝ))) •
                nestedRay u.2 + (0 : ℝ) • nestedRay (u.2 + 1) := by
            simp only [nestedDrawingPos, hv2, zero_smul, add_zero, smul_smul, add_smul]
          rw [hz, triGauge_smul_add _ _ (by positivity) le_rfl, add_zero]
          have hv1 : ((v.1.val + 1 : ℕ) : ℝ) = ((u.1.val + 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by omega : v.1.val + 1 = u.1.val + 1 + 1)
          nlinarith
        · have hz : (1 - t) • nestedDrawingPos u + t • nestedDrawingPos v =
              ((1 - t) * ((u.1.val + 1 : ℕ) : ℝ)) • nestedRay u.2 +
                (t * ((v.1.val + 1 : ℕ) : ℝ)) • nestedRay (u.2 + 1) := by
            simp only [nestedDrawingPos, hv2, smul_smul]
          rw [hz, triGauge_smul_add _ _ (by positivity) (by positivity)]
          have hv1 : ((v.1.val + 1 : ℕ) : ℝ) = ((u.1.val + 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by omega : v.1.val + 1 = u.1.val + 1 + 1)
          nlinarith
      · rcases h2 with hv2 | hv2
        · have hz : (1 - t) • nestedDrawingPos u + t • nestedDrawingPos v =
              (((1 - t) * ((u.1.val + 1 : ℕ) : ℝ) + t * ((v.1.val + 1 : ℕ) : ℝ))) •
                nestedRay u.2 + (0 : ℝ) • nestedRay (u.2 + 1) := by
            simp only [nestedDrawingPos, hv2, zero_smul, add_zero, smul_smul, add_smul]
          rw [hz, triGauge_smul_add _ _ (by positivity) le_rfl, add_zero]
          have hv1 : ((v.1.val + 1 : ℕ) : ℝ) = ((u.1.val + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : v.1.val + 1 = u.1.val + 2)
          have hu1 : ((u.1.val + 2 : ℕ) : ℝ) = ((u.1.val + 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by omega : u.1.val + 2 = u.1.val + 1 + 1)
          nlinarith
        · have hz : (1 - t) • nestedDrawingPos u + t • nestedDrawingPos v =
              ((1 - t) * ((u.1.val + 1 : ℕ) : ℝ)) • nestedRay u.2 +
                (t * ((v.1.val + 1 : ℕ) : ℝ)) • nestedRay (u.2 + 1) := by
            simp only [nestedDrawingPos, hv2, smul_smul]
          rw [hz, triGauge_smul_add _ _ (by positivity) (by positivity)]
          have hv1 : ((v.1.val + 1 : ℕ) : ℝ) = ((u.1.val + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : v.1.val + 1 = u.1.val + 2)
          have hu1 : ((u.1.val + 2 : ℕ) : ℝ) = ((u.1.val + 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by omega : u.1.val + 2 = u.1.val + 1 + 1)
          nlinarith
      · rcases h2 with hv2 | hv2
        · left
          refine ⟨hv2.symm, (1 - t) * ((u.1.val + 1 : ℕ) : ℝ) + t * ((v.1.val + 1 : ℕ) : ℝ),
            by positivity, ?_⟩
          simp only [nestedDrawingPos, hv2, smul_smul, add_smul]
        · right
          have hne2 : u.2 ≠ v.2 := by
            rw [hv2]; obtain ⟨_, u2⟩ := u; dsimp only; fin_cases u2 <;> decide
          refine ⟨hne2, u.2, by simp [hv2], Or.inl ⟨rfl, rfl, hv2⟩,
            (1 - t) * ((u.1.val + 1 : ℕ) : ℝ), t * ((v.1.val + 1 : ℕ) : ℝ),
            by positivity, by positivity, ?_⟩
          simp only [nestedDrawingPos, hv2, smul_smul]
    · right
      refine ⟨v.1.val, ?_, ?_, Or.inr ⟨rfl, h1.symm⟩, ?_⟩
      · rcases h2 with hu2 | hu2
        · have hz : (1 - t) • nestedDrawingPos u + t • nestedDrawingPos v =
              (((1 - t) * ((u.1.val + 1 : ℕ) : ℝ) + t * ((v.1.val + 1 : ℕ) : ℝ))) •
                nestedRay v.2 + (0 : ℝ) • nestedRay (v.2 + 1) := by
            simp only [nestedDrawingPos, hu2, zero_smul, add_zero, smul_smul, add_smul]
          rw [hz, triGauge_smul_add _ _ (by positivity) le_rfl, add_zero]
          have hu1 : ((u.1.val + 1 : ℕ) : ℝ) = ((v.1.val + 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by omega : u.1.val + 1 = v.1.val + 1 + 1)
          nlinarith
        · have hz : (1 - t) • nestedDrawingPos u + t • nestedDrawingPos v =
              (t * ((v.1.val + 1 : ℕ) : ℝ)) • nestedRay v.2 +
                ((1 - t) * ((u.1.val + 1 : ℕ) : ℝ)) • nestedRay (v.2 + 1) := by
            simp only [nestedDrawingPos, hu2, smul_smul, add_comm]
          rw [hz, triGauge_smul_add _ _ (by positivity) (by positivity)]
          have hu1 : ((u.1.val + 1 : ℕ) : ℝ) = ((v.1.val + 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by omega : u.1.val + 1 = v.1.val + 1 + 1)
          nlinarith
      · rcases h2 with hu2 | hu2
        · have hz : (1 - t) • nestedDrawingPos u + t • nestedDrawingPos v =
              (((1 - t) * ((u.1.val + 1 : ℕ) : ℝ) + t * ((v.1.val + 1 : ℕ) : ℝ))) •
                nestedRay v.2 + (0 : ℝ) • nestedRay (v.2 + 1) := by
            simp only [nestedDrawingPos, hu2, zero_smul, add_zero, smul_smul, add_smul]
          rw [hz, triGauge_smul_add _ _ (by positivity) le_rfl, add_zero]
          have hu1 : ((u.1.val + 1 : ℕ) : ℝ) = ((v.1.val + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : u.1.val + 1 = v.1.val + 2)
          have hv1 : ((v.1.val + 2 : ℕ) : ℝ) = ((v.1.val + 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by omega : v.1.val + 2 = v.1.val + 1 + 1)
          nlinarith
        · have hz : (1 - t) • nestedDrawingPos u + t • nestedDrawingPos v =
              (t * ((v.1.val + 1 : ℕ) : ℝ)) • nestedRay v.2 +
                ((1 - t) * ((u.1.val + 1 : ℕ) : ℝ)) • nestedRay (v.2 + 1) := by
            simp only [nestedDrawingPos, hu2, smul_smul, add_comm]
          rw [hz, triGauge_smul_add _ _ (by positivity) (by positivity)]
          have hu1 : ((u.1.val + 1 : ℕ) : ℝ) = ((v.1.val + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : u.1.val + 1 = v.1.val + 2)
          have hv1 : ((v.1.val + 2 : ℕ) : ℝ) = ((v.1.val + 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by omega : v.1.val + 2 = v.1.val + 1 + 1)
          nlinarith
      · rcases h2 with hu2 | hu2
        · left
          refine ⟨hu2, (1 - t) * ((u.1.val + 1 : ℕ) : ℝ) + t * ((v.1.val + 1 : ℕ) : ℝ),
            by positivity, ?_⟩
          simp only [nestedDrawingPos, hu2, smul_smul, add_smul]
        · right
          have hne2 : u.2 ≠ v.2 := by
            rw [hu2]; obtain ⟨_, v2⟩ := v; dsimp only; fin_cases v2 <;> decide
          refine ⟨hne2, v.2, by rw [hu2, Set.pair_comm], Or.inr ⟨rfl, rfl, hu2⟩,
            t * ((v.1.val + 1 : ℕ) : ℝ), (1 - t) * ((u.1.val + 1 : ℕ) : ℝ),
            by positivity, by positivity, ?_⟩
          simp only [nestedDrawingPos, hu2, smul_smul, add_comm]
  -- Helper: an open sector point never lies on a ray, and two distinct open sectors are disjoint!
  have hsector_ne_ray : ∀ {j₁ j₂ : Fin 3} {a b c : ℝ}, 0 < a → 0 < b → 0 < c →
      a • nestedRay j₁ + b • nestedRay (j₁ + 1) ≠ c • nestedRay j₂ := by
    intro j₁ j₂ a b c ha hb hc heq
    have hs := nested_open_sector_signs ha hb j₁
    have hr := nested_ray_signs hc j₂
    rw [heq] at hs
    fin_cases j₁ <;> fin_cases j₂
    all_goals
      dsimp only at hs hr
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, true_implies] at hs hr
      linarith
  have hsector_eq : ∀ {j₁ j₂ : Fin 3} {a₁ b₁ a₂ b₂ : ℝ},
      0 < a₁ → 0 < b₁ → 0 < a₂ → 0 < b₂ →
      a₁ • nestedRay j₁ + b₁ • nestedRay (j₁ + 1) =
        a₂ • nestedRay j₂ + b₂ • nestedRay (j₂ + 1) → j₁ = j₂ := by
    intro j₁ j₂ a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ heq
    have hs1 := nested_open_sector_signs ha₁ hb₁ j₁
    have hs2 := nested_open_sector_signs ha₂ hb₂ j₂
    rw [heq] at hs1
    fin_cases j₁ <;> fin_cases j₂ <;> try rfl
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, true_implies] at hs1 hs2
      linarith
  have hray_eq : ∀ {j₁ j₂ : Fin 3} {a₁ a₂ : ℝ}, 0 < a₁ → 0 < a₂ →
      a₁ • nestedRay j₁ = a₂ • nestedRay j₂ → j₁ = j₂ := by
    intro j₁ j₂ a₁ a₂ ha₁ ha₂ heq
    have hr1 := nested_ray_signs ha₁ j₁
    have hr2 := nested_ray_signs ha₂ j₂
    rw [heq] at hr1
    fin_cases j₁ <;> fin_cases j₂ <;> try rfl
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, true_implies] at hr1 hr2
      linarith
  refine ⟨hinj, ?_, ?_, ?_, ?_⟩
  · intro u v huv s t hst
    have hne : nestedDrawingPos u ≠ nestedDrawingPos v := hinj.ne huv.ne
    have h1 : (1 - (s : ℝ)) • nestedDrawingPos u + (s : ℝ) • nestedDrawingPos v =
        (1 - (t : ℝ)) • nestedDrawingPos u + (t : ℝ) • nestedDrawingPos v := by
      simpa [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] using hst
    have h2 : ((s : ℝ) - (t : ℝ)) • (nestedDrawingPos v - nestedDrawingPos u) = 0 := by
      calc ((s : ℝ) - (t : ℝ)) • (nestedDrawingPos v - nestedDrawingPos u)
          = ((1 - (s : ℝ)) • nestedDrawingPos u + (s : ℝ) • nestedDrawingPos v) -
            ((1 - (t : ℝ)) • nestedDrawingPos u + (t : ℝ) • nestedDrawingPos v) := by module
        _ = 0 := sub_eq_zero.mpr h1
    rcases smul_eq_zero.mp h2 with hst' | hdiff
    · exact Subtype.ext (sub_eq_zero.mp hst')
    · exact absurd (sub_eq_zero.mp hdiff).symm hne
  · intro u v _
    rw [_root_.Path.range_segment, _root_.Path.range_segment, segment_symm]
  · intro u v huv w hw
    rcases hw with ⟨t, ⟨ht0, ht1⟩, htw⟩
    have ht0' : (0 : ℝ) < (t : ℝ) := ht0
    have ht1' : (t : ℝ) < 1 := ht1
    have htw' : (1 - (t : ℝ)) • nestedDrawingPos u + (t : ℝ) • nestedDrawingPos v =
        nestedDrawingPos w := by
      simpa [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] using htw
    rcases hedge_info huv ht0' ht1' with
        ⟨_, _, j, _, a, b, ha, hb, hz⟩ | ⟨i, hlo, hhi, _, _⟩
    · exact hsector_ne_ray ha hb (by positivity : (0 : ℝ) < ((w.1.val + 1 : ℕ) : ℝ))
        (hz.symm.trans htw')
    · have hgw : triGauge (nestedDrawingPos w) = ((w.1.val + 1 : ℕ) : ℝ) := by
        have := triGauge_smul_add ((w.1.val + 1 : ℕ) : ℝ) 0 (Nat.cast_nonneg _) le_rfl w.2
        simpa [nestedDrawingPos] using this
      rw [htw', hgw] at hlo hhi
      have h1 : i + 1 < w.1.val + 1 := by exact_mod_cast hlo
      have h2 : w.1.val + 1 < i + 2 := by exact_mod_cast hhi
      omega
  · intro u v u' v' huv huv' hne
    rw [Set.disjoint_left]
    rintro z ⟨s, ⟨hs0, hs1⟩, rfl⟩ ⟨t, ⟨ht0, ht1⟩, hst⟩
    have hs0' : (0 : ℝ) < (s : ℝ) := hs0
    have hs1' : (s : ℝ) < 1 := hs1
    have ht0' : (0 : ℝ) < (t : ℝ) := ht0
    have ht1' : (t : ℝ) < 1 := ht1
    have hst' : (1 - (t : ℝ)) • nestedDrawingPos u' + (t : ℝ) • nestedDrawingPos v' =
        (1 - (s : ℝ)) • nestedDrawingPos u + (s : ℝ) • nestedDrawingPos v := by
      simpa [_root_.Path.segment_apply, AffineMap.lineMap_apply_module] using hst
    have hi1 := hedge_info huv hs0' hs1'
    have hi2 := hedge_info huv' ht0' ht1'
    rcases hi1 with ⟨huv1, hg1, j₁, hpair1, a₁, b₁, ha₁, hb₁, hz1⟩ |
        ⟨i₁, hlo1, hhi1, hring1, htyp1⟩
    · rcases hi2 with ⟨huv2, hg2, j₂, hpair2, a₂, b₂, ha₂, hb₂, hz2⟩ |
          ⟨i₂, hlo2, hhi2, _, _⟩
      · have hring_eq : u.1 = u'.1 := by
          have hg := hg1.symm.trans (congrArg triGauge hst'.symm |>.trans hg2)
          have hnat : u.1.val + 1 = u'.1.val + 1 := Nat.cast_injective hg
          exact Fin.ext (by omega)
        have hj : j₁ = j₂ := hsector_eq ha₁ hb₁ ha₂ hb₂ (hz1.symm.trans (hst'.symm.trans hz2))
        subst hj
        have hpair_eq : ({u.2, v.2} : Set (Fin 3)) = {u'.2, v'.2} := hpair1.trans hpair2.symm
        apply hne
        have hu1 : u.2 ∈ ({u'.2, v'.2} : Set (Fin 3)) := hpair_eq ▸ by simp
        have hv1 : v.2 ∈ ({u'.2, v'.2} : Set (Fin 3)) := hpair_eq ▸ by simp
        have hne_uv : u.2 ≠ v.2 := fun h ↦ huv.ne (Prod.ext huv1 h)
        rcases hu1 with h1 | h1 <;> rcases hv1 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne_uv
        · rw [Prod.ext hring_eq h1, Prod.ext (huv1.symm.trans (hring_eq.trans huv2)) h2]
        · rw [Prod.ext (hring_eq.trans huv2) h1, Prod.ext (huv1.symm.trans hring_eq) h2,
            Sym2.eq_swap]
        · exact absurd (h1.trans h2.symm) hne_uv
      · rw [hst', hg1] at hlo2 hhi2
        have h1 : i₂ + 1 < u.1.val + 1 := by exact_mod_cast hlo2
        have h2 : u.1.val + 1 < i₂ + 2 := by exact_mod_cast hhi2
        omega
    · rcases hi2 with ⟨_, hg2, _, _, _, _, _, _, _⟩ | ⟨i₂, hlo2, hhi2, hring2, htyp2⟩
      · rw [← hst', hg2] at hlo1 hhi1
        have h1 : i₁ + 1 < u'.1.val + 1 := by exact_mod_cast hlo1
        have h2 : u'.1.val + 1 < i₁ + 2 := by exact_mod_cast hhi1
        omega
      · rw [hst'] at hlo2 hhi2
        have hi_eq : i₁ = i₂ := by
          have h1 : (i₁ + 1 : ℕ) < i₂ + 2 := by exact_mod_cast hlo1.trans hhi2
          have h2 : (i₂ + 1 : ℕ) < i₁ + 2 := by exact_mod_cast hlo2.trans hhi1
          omega
        subst hi_eq
        rcases htyp1 with ⟨h2eq1, a₁, ha₁, hz1⟩ | ⟨_, j₁, _, hcase1, a₁, b₁, ha₁, hb₁, hz1⟩
        · rcases htyp2 with ⟨h2eq2, a₂, ha₂, hz2⟩ | ⟨_, j₂, _, _, a₂, b₂, ha₂, hb₂, hz2⟩
          · have hj : u.2 = u'.2 := hray_eq ha₁ ha₂ (hz1.symm.trans (hst'.symm.trans hz2))
            apply hne
            rcases hring1 with ⟨hu1, hv1⟩ | ⟨hv1, hu1⟩ <;>
              rcases hring2 with ⟨hu2, hv2⟩ | ⟨hv2, hu2⟩
            · rw [Prod.ext (Fin.ext (hu1.trans hu2.symm)) hj,
                Prod.ext (Fin.ext (hv1.trans hv2.symm)) (h2eq1.symm.trans (hj.trans h2eq2))]
            · rw [Prod.ext (Fin.ext (hu1.trans hv2.symm)) (hj.trans h2eq2),
                Prod.ext (Fin.ext (hv1.trans hu2.symm)) (h2eq1.symm.trans hj), Sym2.eq_swap]
            · rw [Prod.ext (Fin.ext (hu1.trans hv2.symm)) (hj.trans h2eq2),
                Prod.ext (Fin.ext (hv1.trans hu2.symm)) (h2eq1.symm.trans hj), Sym2.eq_swap]
            · rw [Prod.ext (Fin.ext (hu1.trans hu2.symm)) hj,
                Prod.ext (Fin.ext (hv1.trans hv2.symm)) (h2eq1.symm.trans (hj.trans h2eq2))]
          · exact hsector_ne_ray ha₂ hb₂ ha₁ (hz2.symm.trans (hst'.trans hz1))
        · rcases htyp2 with ⟨_, a₂, ha₂, hz2⟩ | ⟨_, j₂, _, hcase2, a₂, b₂, ha₂, hb₂, hz2⟩
          · exact hsector_ne_ray ha₁ hb₁ ha₂ (hz1.symm.trans (hst'.symm.trans hz2))
          · have hj : j₁ = j₂ := hsector_eq ha₁ hb₁ ha₂ hb₂ (hz1.symm.trans (hst'.symm.trans hz2))
            subst hj
            apply hne
            rcases hcase1 with ⟨hu1, hu2, hv2⟩ | ⟨hv1, hv2, hu2⟩ <;>
              rcases hcase2 with ⟨hu1', hu2', hv2'⟩ | ⟨hv1', hv2', hu2'⟩
            · rcases hring1 with ⟨_, hv1⟩ | ⟨hbad, _⟩
              · rcases hring2 with ⟨_, hv1'⟩ | ⟨hbad', _⟩
                · rw [Prod.ext (Fin.ext (hu1.trans hu1'.symm)) (hu2.trans hu2'.symm),
                    Prod.ext (Fin.ext (hv1.trans hv1'.symm)) (hv2.trans hv2'.symm)]
                · omega
              · omega
            · rcases hring1 with ⟨_, hv1⟩ | ⟨hbad, _⟩
              · rcases hring2 with ⟨hbad', _⟩ | ⟨_, hu1'⟩
                · omega
                · rw [Prod.ext (Fin.ext (hu1.trans hv1'.symm)) (hu2.trans hv2'.symm),
                    Prod.ext (Fin.ext (hv1.trans hu1'.symm)) (hv2.trans hu2'.symm), Sym2.eq_swap]
              · omega
            · rcases hring1 with ⟨hbad, _⟩ | ⟨_, hu1⟩
              · omega
              · rcases hring2 with ⟨_, hv1'⟩ | ⟨hbad', _⟩
                · rw [Prod.ext (Fin.ext (hu1.trans hv1'.symm)) (hu2.trans hv2'.symm),
                    Prod.ext (Fin.ext (hv1.trans hu1'.symm)) (hv2.trans hu2'.symm), Sym2.eq_swap]
                · omega
            · rcases hring1 with ⟨hbad, _⟩ | ⟨_, hu1⟩
              · omega
              · rcases hring2 with ⟨hbad', _⟩ | ⟨_, hu1'⟩
                · omega
                · rw [Prod.ext (Fin.ext (hu1.trans hu1'.symm)) (hu2.trans hu2'.symm),
                    Prod.ext (Fin.ext (hv1.trans hv1'.symm)) (hv2.trans hv2'.symm)]

/-- The maximal planar nested triangles graph on `3k` vertices (`k ≥ 1`) is maximal planar. -/
theorem isMaximalPlanarGraph_nestedTrianglesGraph (k : ℕ) (hk : 1 ≤ k) :
    (nestedTrianglesGraph k).IsMaximalPlanarGraph := by
  classical
  rw [SimpleGraph.isMaximalPlanarGraph_iff]
  have htop : (nestedTrianglesGraph k).IsTopologicallyPlanar :=
    (isPlanarDrawing_nestedTrianglesGraph k).isTopologicallyPlanar
  -- Compute `|E| = 9k - 6` via handshaking (`∑ v, deg v = 18k - 12`).
  have hdeg : ∀ v : Fin k × Fin 3,
      (nestedTrianglesGraph k).degree v =
        2 + (if v.1.val + 1 < k then 2 else 0) + (if 0 < v.1.val then 2 else 0) := by
    intro ⟨i, j⟩
    have hnb : (nestedTrianglesGraph k).neighborFinset (i, j) =
        ({(i, j + 1), (i, j + 2)} : Finset (Fin k × Fin 3)) ∪
        (if h : i.val + 1 < k then {((⟨i.val + 1, h⟩ : Fin k), j),
          ((⟨i.val + 1, h⟩ : Fin k), j + 1)} else ∅) ∪
        (if h : 0 < i.val then {((⟨i.val - 1, by omega⟩ : Fin k), j),
          ((⟨i.val - 1, by omega⟩ : Fin k), j + 2)} else ∅) := by
      ext ⟨i', j'⟩
      split_ifs with h1 h2 <;>
        simp only [SimpleGraph.mem_neighborFinset, nestedTrianglesGraph_adj, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false, Prod.mk.injEq]
      · constructor
        · rintro (⟨hii, hjj⟩ | ⟨hup, hjj⟩ | ⟨hdn, hjj⟩)
          · left; left
            have : j' = j + 1 ∨ j' = j + 2 := by
              fin_cases j <;> fin_cases j' <;> simp_all
            rcases this with rfl | rfl
            · exact Or.inl ⟨hii.symm, rfl⟩
            · exact Or.inr ⟨hii.symm, rfl⟩
          · left; right
            have hi' : i' = ⟨i.val + 1, h1⟩ := Fin.ext hup.symm
            rcases hjj with rfl | rfl
            · exact Or.inl ⟨hi', rfl⟩
            · exact Or.inr ⟨hi', rfl⟩
          · right
            have hi' : i' = ⟨i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
            have hj' : j' = j ∨ j' = j + 2 := by
              rcases hjj with h | h
              · exact Or.inl h.symm
              · right; fin_cases j <;> fin_cases j' <;> simp_all
            rcases hj' with rfl | rfl
            · exact Or.inl ⟨hi', rfl⟩
            · exact Or.inr ⟨hi', rfl⟩
        · rintro (((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) |
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
          · exact Or.inl ⟨rfl, by fin_cases j <;> decide⟩
          · exact Or.inl ⟨rfl, by fin_cases j <;> decide⟩
          · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
          · exact Or.inr (Or.inr ⟨by simp; omega, Or.inl rfl⟩)
          · exact Or.inr (Or.inr ⟨by simp; omega, Or.inr (by fin_cases j <;> decide)⟩)
      · constructor
        · rintro (⟨hii, hjj⟩ | ⟨hup, hjj⟩ | ⟨hdn, _⟩)
          · left
            have : j' = j + 1 ∨ j' = j + 2 := by fin_cases j <;> fin_cases j' <;> simp_all
            rcases this with rfl | rfl
            · exact Or.inl ⟨hii.symm, rfl⟩
            · exact Or.inr ⟨hii.symm, rfl⟩
          · right
            have hi' : i' = ⟨i.val + 1, h1⟩ := Fin.ext hup.symm
            rcases hjj with rfl | rfl
            · exact Or.inl ⟨hi', rfl⟩
            · exact Or.inr ⟨hi', rfl⟩
          · omega
        · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
          · exact Or.inl ⟨rfl, by fin_cases j <;> decide⟩
          · exact Or.inl ⟨rfl, by fin_cases j <;> decide⟩
          · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
      · constructor
        · rintro (⟨hii, hjj⟩ | ⟨hup, _⟩ | ⟨hdn, hjj⟩)
          · left
            have : j' = j + 1 ∨ j' = j + 2 := by fin_cases j <;> fin_cases j' <;> simp_all
            rcases this with rfl | rfl
            · exact Or.inl ⟨hii.symm, rfl⟩
            · exact Or.inr ⟨hii.symm, rfl⟩
          · omega
          · right
            have hi' : i' = ⟨i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
            have hj' : j' = j ∨ j' = j + 2 := by
              rcases hjj with h | h
              · exact Or.inl h.symm
              · right; fin_cases j <;> fin_cases j' <;> simp_all
            rcases hj' with rfl | rfl
            · exact Or.inl ⟨hi', rfl⟩
            · exact Or.inr ⟨hi', rfl⟩
        · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
          · exact Or.inl ⟨rfl, by fin_cases j <;> decide⟩
          · exact Or.inl ⟨rfl, by fin_cases j <;> decide⟩
          · exact Or.inr (Or.inr ⟨by simp; omega, Or.inl rfl⟩)
          · exact Or.inr (Or.inr ⟨by simp; omega, Or.inr (by fin_cases j <;> decide)⟩)
      · constructor
        · rintro (⟨hii, hjj⟩ | ⟨hup, _⟩ | ⟨hdn, _⟩)
          · have : j' = j + 1 ∨ j' = j + 2 := by fin_cases j <;> fin_cases j' <;> simp_all
            rcases this with rfl | rfl
            · exact Or.inl ⟨hii.symm, rfl⟩
            · exact Or.inr ⟨hii.symm, rfl⟩
          · omega
          · omega
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl ⟨rfl, by fin_cases j <;> decide⟩
          · exact Or.inl ⟨rfl, by fin_cases j <;> decide⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb]
    have hdisj1 : Disjoint ({(i, j + 1), (i, j + 2)} : Finset (Fin k × Fin 3))
        (if h : i.val + 1 < k then {((⟨i.val + 1, h⟩ : Fin k), j),
          ((⟨i.val + 1, h⟩ : Fin k), j + 1)} else ∅) := by
      split_ifs with h1
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
          have := congrArg (fun p : Fin k × Fin 3 ↦ p.1.val) h <;> simp at this
      · exact Finset.disjoint_empty_right _
    have hdisj2 : Disjoint (({(i, j + 1), (i, j + 2)} : Finset (Fin k × Fin 3)) ∪
        (if h : i.val + 1 < k then {((⟨i.val + 1, h⟩ : Fin k), j),
          ((⟨i.val + 1, h⟩ : Fin k), j + 1)} else ∅))
        (if h : 0 < i.val then {((⟨i.val - 1, by omega⟩ : Fin k), j),
          ((⟨i.val - 1, by omega⟩ : Fin k), j + 2)} else ∅) := by
      split_ifs with h1 h2
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with ((rfl | rfl) | (rfl | rfl)) <;> rcases hx2 with h | h <;>
          have := congrArg (fun p : Fin k × Fin 3 ↦ p.1.val) h <;> simp at this <;> omega
      · exact Finset.disjoint_empty_right _
      · rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, or_false] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
          have := congrArg (fun p : Fin k × Fin 3 ↦ p.1.val) h <;> simp at this <;> omega
      · exact Finset.disjoint_empty_right _
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
    have hc0 : ({(i, j + 1), (i, j + 2)} : Finset (Fin k × Fin 3)).card = 2 := by
      rw [Finset.card_pair]; intro h; have := congrArg Prod.snd h; fin_cases j <;> simp at this
    have hc1 : (if h : i.val + 1 < k then ({((⟨i.val + 1, h⟩ : Fin k), j),
        ((⟨i.val + 1, h⟩ : Fin k), j + 1)} : Finset (Fin k × Fin 3)) else ∅).card =
        if i.val + 1 < k then 2 else 0 := by
      split_ifs with h1
      · rw [Finset.card_pair]; intro h; have := congrArg Prod.snd h; fin_cases j <;> simp at this
      · simp
    have hc2 : (if h : 0 < i.val then ({((⟨i.val - 1, by omega⟩ : Fin k), j),
        ((⟨i.val - 1, by omega⟩ : Fin k), j + 2)} : Finset (Fin k × Fin 3)) else ∅).card =
        if 0 < i.val then 2 else 0 := by
      split_ifs with h2
      · rw [Finset.card_pair]; intro h; have := congrArg Prod.snd h; fin_cases j <;> simp at this
      · simp
    rw [hc0, hc1, hc2]
  have hsum_deg : ∑ v : Fin k × Fin 3, (nestedTrianglesGraph k).degree v = 18 * k - 12 := by
    simp_rw [hdeg]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin k,
        (∑ _y : Fin 3, (2 + (if x.val + 1 < k then 2 else 0) + (if 0 < x.val then 2 else 0))) =
        3 * (2 + (if x.val + 1 < k then 2 else 0) + (if 0 < x.val then 2 else 0)) :=
      fun _ ↦ by simp
    simp_rw [hinner]
    have hup : ∑ i : Fin k, (if i.val + 1 < k then 2 else 0) = 2 * (k - 1) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      have hcard : (Finset.univ.filter (fun i : Fin k ↦ i.val + 1 < k)).card = k - 1 := by
        have heq : Finset.univ.filter (fun i : Fin k ↦ i.val + 1 < k) =
            Finset.univ.erase ⟨k - 1, by omega⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            and_true, ne_eq, Fin.ext_iff]; omega
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [hcard]; ring
    have hdn : ∑ i : Fin k, (if 0 < i.val then 2 else 0) = 2 * (k - 1) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      have hcard : (Finset.univ.filter (fun i : Fin k ↦ 0 < i.val)).card = k - 1 := by
        have heq : Finset.univ.filter (fun i : Fin k ↦ 0 < i.val) =
            Finset.univ.erase ⟨0, by omega⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            and_true, ne_eq, Fin.ext_iff]; omega
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [hcard]; ring
    have hmul3 : ∀ f : Fin k → ℕ, ∑ i : Fin k, 3 * f i = 3 * ∑ i : Fin k, f i :=
      fun f ↦ (Finset.mul_sum Finset.univ f 3).symm
    have hsplit : ∑ i : Fin k, 3 * (2 + (if i.val + 1 < k then 2 else 0) +
        (if 0 < i.val then 2 else 0)) =
        3 * (∑ _i : Fin k, 2 + ∑ i : Fin k, (if i.val + 1 < k then 2 else 0) +
          ∑ i : Fin k, (if 0 < i.val then 2 else 0)) := by
      rw [hmul3, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hsplit, hup, hdn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hedg : (nestedTrianglesGraph k).edgeSet.ncard = 9 * k - 6 := by
    have hhs := (nestedTrianglesGraph k).sum_degrees_eq_twice_card_edges
    rw [hsum_deg] at hhs
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  refine ⟨by simp [Nat.card_eq_fintype_card]; omega, htop.isKuratowskiPlanar, ?_⟩
  rw [hedg, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

/-! ### 3. Topological Nesting of Rings in `nestedTrianglesGraph k` -/

/-- The Jordan curve of ring `i` in a straight-line planar drawing of `nestedTrianglesGraph k`. -/
abbrev ringCurve {k : ℕ} (ν : Fin k × Fin 3 → ℂ) (i : Fin k) : Set ℂ :=
  segment ℝ (ν (i, 0)) (ν (i, 1)) ∪ segment ℝ (ν (i, 1)) (ν (i, 2)) ∪
    segment ℝ (ν (i, 2)) (ν (i, 0))

/-- Helper: an element `t : unitInterval` distinct from `0` and `1` lies in `Set.Ioo 0 1`. -/
theorem unitInterval_mem_Ioo {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    t ∈ Set.Ioo (0 : unitInterval) 1 :=
  ⟨lt_of_le_of_ne t.2.1 h0.symm, lt_of_le_of_ne t.2.2 h1⟩

theorem ring_adj_01 {k : ℕ} (i : Fin k) :
    (nestedTrianglesGraph k).Adj (i, 0) (i, 1) :=
  nestedTrianglesGraph_adj.mpr (Or.inl ⟨rfl, by simp⟩)

theorem ring_adj_12 {k : ℕ} (i : Fin k) :
    (nestedTrianglesGraph k).Adj (i, 1) (i, 2) :=
  nestedTrianglesGraph_adj.mpr (Or.inl ⟨rfl, by simp⟩)

theorem ring_adj_20 {k : ℕ} (i : Fin k) :
    (nestedTrianglesGraph k).Adj (i, 2) (i, 0) :=
  nestedTrianglesGraph_adj.mpr (Or.inl ⟨rfl, by simp⟩)

theorem isJordanCurve_ringCurve {k : ℕ} {ν : Fin k × Fin 3 → ℂ}
    (hE : (nestedTrianglesGraph k).IsPlanarDrawing ν
      (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))) (i : Fin k) :
    TauCeti.IsJordanCurve (ringCurve ν i) := by
  have h := hE.isJordanCurve_triangle (ring_adj_01 i) (ring_adj_12 i) (ring_adj_20 i)
  simpa only [ringCurve, _root_.Path.range_segment] using h

theorem ring_cross2D_ne {k : ℕ} {ν : Fin k × Fin 3 → ℂ}
    (hE : (nestedTrianglesGraph k).IsPlanarDrawing ν
      (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))) (i : Fin k) :
    SimpleGraph.cross2D (ν (i, 1) - ν (i, 0)) (ν (i, 2) - ν (i, 0)) ≠ 0 := by
  intro hcr0
  have hiff := SimpleGraph.isPlanarDrawing_iff.mp hE
  have h01 : ν (i, 0) ≠ ν (i, 1) := hiff.1.ne (fun h ↦ by have := congrArg Prod.snd h; simp at this)
  have h12 : ν (i, 1) ≠ ν (i, 2) := hiff.1.ne (fun h ↦ by have := congrArg Prod.snd h; simp at this)
  have h20 : ν (i, 2) ≠ ν (i, 0) := hiff.1.ne (fun h ↦ by have := congrArg Prod.snd h; simp at this)
  set d₁ : ℂ := ν (i, 1) - ν (i, 0)
  set d₂ : ℂ := ν (i, 2) - ν (i, 0)
  have hd1_ne : d₁ ≠ 0 := sub_ne_zero.mpr h01.symm
  have hd2_ne : d₂ ≠ 0 := sub_ne_zero.mpr h20
  have hns : 0 < Complex.normSq d₁ := Complex.normSq_pos.mpr hd1_ne
  set t : ℝ := (d₁.re * d₂.re + d₁.im * d₂.im) / Complex.normSq d₁
  have hd2_eq : d₂ = t • d₁ := by
    have hcr' : d₁.re * d₂.im - d₁.im * d₂.re = 0 := hcr0
    have hns_eq : Complex.normSq d₁ = d₁.re * d₁.re + d₁.im * d₁.im := Complex.normSq_apply d₁
    apply Complex.ext
    · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, t]
      rw [div_mul_eq_mul_div, eq_div_iff hns.ne', hns_eq]
      linear_combination -d₁.im * hcr'
    · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, t]
      rw [div_mul_eq_mul_div, eq_div_iff hns.ne', hns_eq]
      linear_combination d₁.re * hcr'
  have ht_ne0 : t ≠ 0 := fun ht0 ↦ by rw [ht0, zero_smul] at hd2_eq; exact hd2_ne hd2_eq
  have ht_ne1 : t ≠ 1 := fun ht1 ↦ by
    rw [ht1, one_smul] at hd2_eq
    dsimp only [d₁, d₂] at hd2_eq
    exact h12 (by linear_combination -hd2_eq)
  rcases lt_or_gt_of_ne ht_ne0 with ht_neg | ht_pos
  · set s : ℝ := 1 / (1 - t)
    have hs0 : 0 < s := by dsimp only [s]; exact div_pos one_pos (by linarith)
    have hs1 : s < 1 := by dsimp only [s]; rw [div_lt_one (by linarith)]; linarith
    refine hiff.2.2.2.1 (ring_adj_12 i) (i, 0) ⟨⟨s, hs0.le, hs1.le⟩, ⟨hs0, hs1⟩, ?_⟩
    simp only [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    have h1s : 1 - s = (-t) / (1 - t) := by
      dsimp only [s]; field_simp [show 1 - t ≠ 0 by linarith]; ring
    have h2eq : ν (i, 2) = ν (i, 0) + t • (ν (i, 1) - ν (i, 0)) := by
      dsimp only [d₁, d₂] at hd2_eq; linear_combination hd2_eq
    rw [h2eq, h1s]; dsimp only [s]
    have hne1 : (1 - t : ℝ) ≠ 0 := by linarith
    calc (-t / (1 - t)) • ν (i, 1) + (1 / (1 - t)) • (ν (i, 0) + t • (ν (i, 1) - ν (i, 0)))
        = ((1 - t) / (1 - t)) • ν (i, 0) + ((-t + t) / (1 - t)) • ν (i, 1) := by
          rw [smul_add, smul_sub, smul_sub, smul_smul, smul_smul]; module
      _ = ν (i, 0) := by rw [div_self hne1, neg_add_cancel, zero_div, one_smul, zero_smul, add_zero]
  · rcases lt_or_gt_of_ne ht_ne1 with ht_lt1 | ht_gt1
    · -- `0 < t < 1`: `ν(i,2)` lies on `openSegment (ν(i,0)) (ν(i,1))`!
      refine hiff.2.2.2.1 (ring_adj_01 i) (i, 2) ⟨⟨t, ht_pos.le, ht_lt1.le⟩, ⟨ht_pos, ht_lt1⟩, ?_⟩
      simp only [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
      dsimp only [d₁, d₂] at hd2_eq
      calc (1 - t) • ν (i, 0) + t • ν (i, 1) = ν (i, 0) + t • (ν (i, 1) - ν (i, 0)) := by module
        _ = ν (i, 2) := by linear_combination -hd2_eq
    · -- `1 < t`: `ν(i,1)` lies on `openSegment (ν(i,0)) (ν(i,2))`!
      set s : ℝ := 1 / t
      have hs0 : 0 < s := by dsimp only [s]; positivity
      have hs1 : s < 1 := by dsimp only [s]; rw [div_lt_one ht_pos]; exact ht_gt1
      refine hiff.2.2.2.1 (ring_adj_20 i).symm (i, 1) ⟨⟨s, hs0.le, hs1.le⟩, ⟨hs0, hs1⟩, ?_⟩
      simp only [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
      have h2eq : ν (i, 2) = ν (i, 0) + t • (ν (i, 1) - ν (i, 0)) := by
        dsimp only [d₁, d₂] at hd2_eq; linear_combination hd2_eq
      rw [h2eq]; dsimp only [s]
      calc (1 - 1 / t) • ν (i, 0) + (1 / t) • (ν (i, 0) + t • (ν (i, 1) - ν (i, 0)))
          = ν (i, 0) + ((1 / t) * t) • (ν (i, 1) - ν (i, 0)) := by
            rw [smul_add, smul_smul]; module
        _ = ν (i, 1) := by rw [one_div_mul_cancel ht_pos.ne', one_smul]; module


end

end

end Papers.arxiv_2108_07441
