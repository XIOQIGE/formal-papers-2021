module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryaman Gupta, Simon Rubinstein-Salzedo,
   "Inscribed triangles of Jordan curves in $\mathbb{R}^{n}$", arXiv:2102.03953,
   https://arxiv.org/abs/2102.03953. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Euclidean.EquilateralTriangle
public import Papers.arxiv_2102_03953.LocallyMonotone
public import Papers.arxiv_2102_03953.TriangleLocus

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Circle.Degree

/-!
# Inscribed Equilateral Triangles at Strongly Locally Monotone Points of Jordan Curves

Formalization of Section 5 (``) of Aryaman Gupta and Simon Rubinstein-Salzedo,
*Inscribed triangles of Jordan curves in $\mathbb{R}^{n}$* (`arXiv:2102.03953v1`, `CC0 1.0`).

Building on the cyclic arc parametrization (`Papers.arxiv_2102_03953.cyclicArc`), the
punctured-plane winding number (`Papers.arxiv_2102_03953.windingNumberAt`), and strong local
monotonicity (`Papers.arxiv_2102_03953.IsStronglyLocallyMonotoneAt`), this module constructs the
rescaled side-ratio paths $R_s$ and loops $L_{s, s'} = R_s * R_{s'}^{-1}$ in $\mathbb{R}^2 \setminus
\{0\}$, proves their path-homotopy and circle-degree obstructions, and establishes that every
strongly locally monotone point of a Jordan curve in $\mathbb{R}^n$ is a vertex of an inscribed
equilateral triangle, verified under standard Lean axioms and instantiated on both the planar unit
circle and the non-planar 3D twisted circle.

## Main declarations

* `Papers.arxiv_2102_03953.phiScale`, `Papers.arxiv_2102_03953.ratioCoordOne`,
  `Papers.arxiv_2102_03953.ratioCoordTwo`, `Papers.arxiv_2102_03953.ratioPath`,
  `Papers.arxiv_2102_03953.puncturedPlaneTwo`, `Papers.arxiv_2102_03953.ratioStartPoint`,
  `Papers.arxiv_2102_03953.ratioEndPoint`, `Papers.arxiv_2102_03953.ratioPathInPunctured`,
  `Papers.arxiv_2102_03953.ratioLoop`: rescaled side-ratio paths and loops in `ℝ² \ {0}`.
* `Papers.arxiv_2102_03953.homotopic_ratioPath`,
  `Papers.arxiv_2102_03953.nullhomotopic_ratioLoop`,
  `Papers.arxiv_2102_03953.exists_ratioPath_first_nonpos`,
  `Papers.arxiv_2102_03953.exists_ratioPath_disjoint_negQuadrant`,
  `Papers.arxiv_2102_03953.not_freeHomotopic_const_ratioLoop`,
  `Papers.arxiv_2102_03953.not_nullhomotopic_ratioLoop`: homotopy and degree obstructions.
* `Papers.arxiv_2102_03953.exists_ratioPath_eq_zero_of_stronglyLocallyMonotone`,
  `Papers.arxiv_2102_03953.exists_inscribed_equilateral_points_of_stronglyLocallyMonotone`,
  `Papers.arxiv_2102_03953.exists_inscribed_equilateral_of_stronglyLocallyMonotone`,
  `Papers.arxiv_2102_03953.IsStronglyLocallyMonotoneCurveAt.exists_inscribed_equilateral`,
  `Papers.arxiv_2102_03953.IsStronglyLocallyMonotoneCurveAt.exists_inscribed_equilateral_points`:
  inscribed equilateral triangle theorem.
* `Papers.arxiv_2102_03953.exists_inscribed_equilateral_unitCircle`,
  `Papers.arxiv_2102_03953.exists_inscribed_equilateral_twistedCircle3D`: 2D and non-planar 3D
  intended-domain witnesses.

## Source correspondence

* Section 5 (``), ratio paths/loops: `phiScale`, `ratioCoordOne`, `ratioCoordTwo`,
  `ratioPath`, `puncturedPlaneTwo`, `ratioPathInPunctured`, `ratioLoop`.
* Lemma 5.6 (``): `homotopic_ratioPath`.
* Lemma 5.7 (``): `nullhomotopic_ratioLoop`.
* Lemma 5.8 (``): `exists_ratioPath_first_nonpos`.
* Lemma 5.9 (``): `exists_ratioPath_disjoint_negQuadrant`.
* Lemma 5.10 (``): `not_freeHomotopic_const_ratioLoop`, `not_nullhomotopic_ratioLoop`.
* Theorem 5.2 (``): `exists_ratioPath_eq_zero_of_stronglyLocallyMonotone`,
  `exists_inscribed_equilateral_points_of_stronglyLocallyMonotone`,
  `exists_inscribed_equilateral_of_stronglyLocallyMonotone`,
  `IsStronglyLocallyMonotoneCurveAt.exists_inscribed_equilateral`,
  `IsStronglyLocallyMonotoneCurveAt.exists_inscribed_equilateral_points`.

## Formalization Notes

Two discrepancies in Section 5 of `arXiv:2102.03953v1` are resolved here and in
`Papers.arxiv_2102_03953.Errata`:
1. Definition 5.1 literally normalizes $\overrightarrow{o\gamma(t)}$ instead of
   $\overrightarrow{op}$; this module uses the fixed-axis projection `axisProj` from
   `Papers.arxiv_2102_03953.LocallyMonotone`.
2. In Lemma 5.9 (``), $s_2$ with $\|\gamma(s_2) - o\| = d$ must lie in
   $(1 - \varepsilon, 1)$ rather than $(0, \varepsilon)$ so $[0, s_2]$ covers
   $[\varepsilon, 1 - \varepsilon]$; `exists_ratioPath_disjoint_negQuadrant` picks $s_2$ there.
-/

public section

open scoped EuclideanGeometry InnerProductSpace RealInnerProductSpace unitInterval

namespace Papers.arxiv_2102_03953

/-! ### Ratio path, ratio loop, and homotopy / degree obstructions -/

section RatioHomotopy

/-- Rescaling map `ϕ_s(t) = s * t` on `[0, 1]`. -/
def phiScale (s t : ℝ) : ℝ :=
  s * t

/-- Definitional unfolding of `phiScale`. -/
theorem phiScale_def (s t : ℝ) : phiScale s t = s * t := by
  rfl

@[simp, grind =]
theorem phiScale_zero (s : ℝ) : phiScale s 0 = 0 := by
  simp [phiScale_def]

@[simp, grind =]
theorem phiScale_one (s : ℝ) : phiScale s 1 = s := by
  simp [phiScale_def]

/-- First side-length ratio `‖γ (s * t) - γ 0‖ / ‖γ s - γ 0‖`. -/
noncomputable def ratioCoordOne {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (s t : ℝ) : ℝ :=
  ‖γ (phiScale s t) - γ 0‖ / ‖γ s - γ 0‖

/-- Definitional unfolding of `ratioCoordOne`. -/
theorem ratioCoordOne_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    ratioCoordOne γ s t = ‖γ (phiScale s t) - γ 0‖ / ‖γ s - γ 0‖ := by
  rfl

/-- Second side-length ratio `‖γ (s * t) - γ s‖ / ‖γ s - γ 0‖`. -/
noncomputable def ratioCoordTwo {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (s t : ℝ) : ℝ :=
  ‖γ (phiScale s t) - γ s‖ / ‖γ s - γ 0‖

/-- Definitional unfolding of `ratioCoordTwo`. -/
theorem ratioCoordTwo_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    ratioCoordTwo γ s t = ‖γ (phiScale s t) - γ s‖ / ‖γ s - γ 0‖ := by
  rfl

/-- Shifted side-ratio path `R_s(t) = (r_{1,s}(t) - 1, r_{2,s}(t) - 1)` in `ℝ²`. -/
noncomputable def ratioPath {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[ratioCoordOne γ s t - 1, ratioCoordTwo γ s t - 1]

/-- Definitional unfolding of `ratioPath`. -/
theorem ratioPath_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    ratioPath γ s t = !₂[ratioCoordOne γ s t - 1, ratioCoordTwo γ s t - 1] := by
  rfl

@[simp, grind =]
theorem ratioPath_apply_zero {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    ratioPath γ s t 0 = ratioCoordOne γ s t - 1 := by
  rfl

@[simp, grind =]
theorem ratioPath_apply_one {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    ratioPath γ s t 1 = ratioCoordTwo γ s t - 1 := by
  rfl

@[simp]
theorem ratioPath_zero_of_ne {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {s : ℝ}
    (hs : γ s ≠ γ 0) : ratioPath γ s 0 = !₂[-1, 0] := by
  have hnorm : ‖γ s - γ 0‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs)
  ext i
  fin_cases i
  · simp [ratioCoordOne_def]
  · simp [ratioCoordTwo_def, norm_sub_rev, div_self hnorm]

@[simp]
theorem ratioPath_one_of_ne {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {s : ℝ}
    (hs : γ s ≠ γ 0) : ratioPath γ s 1 = !₂[0, -1] := by
  have hnorm : ‖γ s - γ 0‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs)
  ext i
  fin_cases i
  · simp [ratioCoordOne_def, div_self hnorm]
  · simp [ratioCoordTwo_def]

/-- Endpoint `ratioPath γ s 0 = !₂[-1, 0]` for `s ∈ (0, 1)` along a simple curve on `[0, 1)`. -/
theorem ratioPath_zero {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hinj : Set.InjOn γ (Set.Ico 0 1))
    {s : ℝ} (hs : s ∈ Set.Ioo 0 1) : ratioPath γ s 0 = !₂[-1, 0] :=
  ratioPath_zero_of_ne fun h ↦ hs.1.ne' (hinj ⟨hs.1.le, hs.2⟩ ⟨le_rfl, zero_lt_one⟩ h)

/-- Endpoint `ratioPath γ s 1 = !₂[0, -1]` for `s ∈ (0, 1)` along a simple curve on `[0, 1)`. -/
theorem ratioPath_one {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hinj : Set.InjOn γ (Set.Ico 0 1))
    {s : ℝ} (hs : s ∈ Set.Ioo 0 1) : ratioPath γ s 1 = !₂[0, -1] :=
  ratioPath_one_of_ne fun h ↦ hs.1.ne' (hinj ⟨hs.1.le, hs.2⟩ ⟨le_rfl, zero_lt_one⟩ h)

/-- Punctured Euclidean plane `ℝ² \ {0}`. -/
abbrev puncturedPlaneTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  puncturedPlaneAt 0

/-- Definitional unfolding of `puncturedPlaneTwo`. -/
theorem puncturedPlaneTwo_def : puncturedPlaneTwo = puncturedPlaneAt 0 := by
  rfl

/-- Complement characterization of `puncturedPlaneTwo`. -/
theorem puncturedPlaneTwo_eq_compl :
    puncturedPlaneTwo = ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) :=
  puncturedPlaneAt_def 0

/-- Membership characterization of `puncturedPlaneTwo`. -/
theorem mem_puncturedPlaneTwo_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ puncturedPlaneTwo ↔ x ≠ 0 :=
  mem_puncturedPlaneAt_iff 0 x

/-- Starting point `(-1, 0)` of the ratio path in `puncturedPlaneTwo`. -/
noncomputable def ratioStartPoint : puncturedPlaneTwo :=
  ⟨!₂[-1, 0], (mem_puncturedPlaneTwo_iff _).mpr fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num at h0⟩

@[simp, grind =]
theorem coe_ratioStartPoint : (ratioStartPoint : EuclideanSpace ℝ (Fin 2)) = !₂[-1, 0] := by
  rfl

/-- Ending point `(0, -1)` of the ratio path in `puncturedPlaneTwo`. -/
noncomputable def ratioEndPoint : puncturedPlaneTwo :=
  ⟨!₂[0, -1], (mem_puncturedPlaneTwo_iff _).mpr fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num at h1⟩

@[simp, grind =]
theorem coe_ratioEndPoint : (ratioEndPoint : EuclideanSpace ℝ (Fin 2)) = !₂[0, -1] := by
  rfl

private lemma seg_mem_Ioo_of_mem_Ioo {s s' : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Set.Ioo (0 : ℝ) 1) (τ : I) :
    (1 - (τ : ℝ)) * s + (τ : ℝ) * s' ∈ Set.Ioo (0 : ℝ) 1 := by
  have h0 : 0 ≤ (τ : ℝ) := τ.2.1
  have h1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.mpr τ.2.2
  constructor
  · rcases eq_or_lt_of_le h0 with hτ0 | hτ0
    · simp [← hτ0, hs.1]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1 hs.1.le) (mul_pos hτ0 hs'.1)
  · rcases eq_or_lt_of_le τ.2.2 with hτ1 | hτ1
    · simp [hτ1, hs'.2]
    · have h1pos : 0 < 1 - (τ : ℝ) := sub_pos.mpr hτ1
      nlinarith [mul_lt_mul_of_pos_left hs.2 h1pos, mul_le_mul_of_nonneg_left hs'.2.le h0]

private lemma continuous_ratioPath_family {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hinj : Set.InjOn γ (Set.Ico 0 1))
    {s s' : ℝ} (hs : s ∈ Set.Ioo 0 1) (hs' : s' ∈ Set.Ioo 0 1) :
    Continuous (fun p : I × I ↦
      ratioPath γ ((1 - (p.1 : ℝ)) * s + (p.1 : ℝ) * s') (p.2 : ℝ)) := by
  let seg : I → ℝ := fun τ ↦ (1 - (τ : ℝ)) * s + (τ : ℝ) * s'
  have hseg_mem : ∀ τ : I, seg τ ∈ Set.Ioo 0 1 := seg_mem_Ioo_of_mem_Ioo hs hs'
  have hγ_s : Continuous (fun p : I × I ↦ γ (seg p.1)) :=
    hcont.comp_continuous (by fun_prop) fun p ↦ Set.Ioo_subset_Icc_self (hseg_mem p.1)
  have hphi_cont : Continuous (fun p : I × I ↦ phiScale (seg p.1) p.2) := by
    simp only [phiScale_def]
    fun_prop
  have hγ_st : Continuous (fun p : I × I ↦ γ (phiScale (seg p.1) p.2)) :=
    hcont.comp_continuous hphi_cont fun p ↦
      ⟨mul_nonneg (hseg_mem p.1).1.le p.2.2.1,
        (mul_le_of_le_one_right (hseg_mem p.1).1.le p.2.2.2).trans (hseg_mem p.1).2.le⟩
  have hdenom_ne : ∀ p : I × I, ‖γ (seg p.1) - γ 0‖ ≠ 0 := fun p ↦
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦
      (hseg_mem p.1).1.ne' (hinj ⟨(hseg_mem p.1).1.le, (hseg_mem p.1).2⟩ ⟨le_rfl, zero_lt_one⟩ h))
  have hr1 : Continuous (fun p : I × I ↦ ratioCoordOne γ (seg p.1) p.2) :=
    ((hγ_st.sub continuous_const).norm).div ((hγ_s.sub continuous_const).norm) hdenom_ne
  have hr2 : Continuous (fun p : I × I ↦ ratioCoordTwo γ (seg p.1) p.2) :=
    ((hγ_st.sub hγ_s).norm).div ((hγ_s.sub continuous_const).norm) hdenom_ne
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact hr1.sub continuous_const
  · exact hr2.sub continuous_const

/-- The ratio path `R_s` viewed as a `Path` in `puncturedPlaneTwo`. -/
noncomputable def ratioPathInPunctured {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hinj : Set.InjOn γ (Set.Ico 0 1))
    {s : ℝ} (hs : s ∈ Set.Ioo 0 1) (h0 : ∀ t ∈ Set.Icc 0 1, ratioPath γ s t ≠ 0) :
    Path ratioStartPoint ratioEndPoint where
  toFun t := ⟨ratioPath γ s t, (mem_puncturedPlaneTwo_iff _).mpr (h0 t t.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hfam := continuous_ratioPath_family hcont hinj hs hs
    exact (hfam.comp (continuous_const.prodMk continuous_id :
      Continuous fun t : I ↦ ((0 : I), t))).congr fun t ↦ by simp
  source' := Subtype.ext (ratioPath_zero hinj hs)
  target' := Subtype.ext (ratioPath_one hinj hs)

@[simp, grind =]
theorem coe_ratioPathInPunctured_apply {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hinj : Set.InjOn γ (Set.Ico 0 1))
    {s : ℝ} (hs : s ∈ Set.Ioo 0 1) (h0 : ∀ t ∈ Set.Icc 0 1, ratioPath γ s t ≠ 0) (t : I) :
    ((ratioPathInPunctured γ hcont hinj hs h0 t : EuclideanSpace ℝ (Fin 2))) = ratioPath γ s t := by
  rfl

/-- Concatenated ratio loop `L_{s, s'} = R_s * R_{s'}⁻¹` based at `ratioStartPoint` in
`puncturedPlaneTwo`. -/
noncomputable def ratioLoop {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hinj : Set.InjOn γ (Set.Ico 0 1))
    {s s' : ℝ} (hs : s ∈ Set.Ioo 0 1) (hs' : s' ∈ Set.Ioo 0 1)
    (h0 : ∀ t ∈ Set.Icc 0 1, ratioPath γ s t ≠ 0)
    (h0' : ∀ t ∈ Set.Icc 0 1, ratioPath γ s' t ≠ 0) :
    Path ratioStartPoint ratioStartPoint :=
  (ratioPathInPunctured γ hcont hinj hs h0).trans
    (ratioPathInPunctured γ hcont hinj hs' h0').symm

/-- Definitional unfolding of `ratioLoop`. -/
theorem ratioLoop_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hinj : Set.InjOn γ (Set.Ico 0 1))
    {s s' : ℝ} (hs : s ∈ Set.Ioo 0 1) (hs' : s' ∈ Set.Ioo 0 1)
    (h0 : ∀ t ∈ Set.Icc 0 1, ratioPath γ s t ≠ 0)
    (h0' : ∀ t ∈ Set.Icc 0 1, ratioPath γ s' t ≠ 0) :
    ratioLoop γ hcont hinj hs hs' h0 h0' =
      (ratioPathInPunctured γ hcont hinj hs h0).trans
        (ratioPathInPunctured γ hcont hinj hs' h0').symm := by
  rfl

/-- If `ratioPath γ s t ≠ 0` for all `s ∈ (0, 1)` and `t ∈ [0, 1]`, then any two ratio paths
`R_s` and `R_{s'}` are path-homotopic in `puncturedPlaneTwo`. -/
theorem homotopic_ratioPath {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hinj : Set.InjOn γ (Set.Ico 0 1))
    (havoid : ∀ s ∈ Set.Ioo 0 1, ∀ t ∈ Set.Icc 0 1, ratioPath γ s t ≠ 0)
    {s s' : ℝ} (hs : s ∈ Set.Ioo 0 1) (hs' : s' ∈ Set.Ioo 0 1) :
    (ratioPathInPunctured γ hcont hinj hs (havoid s hs)).Homotopic
      (ratioPathInPunctured γ hcont hinj hs' (havoid s' hs')) := by
  refine ⟨{
    toFun p := ⟨ratioPath γ ((1 - (p.1 : ℝ)) * s + (p.1 : ℝ) * s') p.2,
      (mem_puncturedPlaneTwo_iff _).mpr (havoid _ (seg_mem_Ioo_of_mem_Ioo hs hs' p.1) p.2 p.2.2)⟩
    continuous_toFun :=
      (continuous_ratioPath_family hcont hinj hs hs').subtype_mk _
    map_zero_left t := Subtype.ext (by simp)
    map_one_left t := Subtype.ext (by simp)
    prop' τ t ht := by
      rcases ht with rfl | ht
      · exact Subtype.ext ((ratioPath_zero hinj (seg_mem_Ioo_of_mem_Ioo hs hs' τ)).trans
          (ratioPath_zero hinj hs).symm)
      · rw [Set.mem_singleton_iff] at ht
        subst ht
        exact Subtype.ext ((ratioPath_one hinj (seg_mem_Ioo_of_mem_Ioo hs hs' τ)).trans
          (ratioPath_one hinj hs).symm)
  }⟩

/-- If `ratioPath γ s t ≠ 0` for all `s ∈ (0, 1)` and `t ∈ [0, 1]`, then every ratio loop
`L_{s, s'}` is nullhomotopic in `puncturedPlaneTwo`. -/
theorem nullhomotopic_ratioLoop {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hinj : Set.InjOn γ (Set.Ico 0 1))
    (havoid : ∀ s ∈ Set.Ioo 0 1, ∀ t ∈ Set.Icc 0 1, ratioPath γ s t ≠ 0)
    {s s' : ℝ} (hs : s ∈ Set.Ioo 0 1) (hs' : s' ∈ Set.Ioo 0 1) :
    (ratioLoop γ hcont hinj hs hs' (havoid s hs) (havoid s' hs')).Homotopic
      (Path.refl ratioStartPoint) :=
  ((homotopic_ratioPath hcont hinj havoid hs hs').hcomp (Path.Homotopic.refl _)).trans
    (Path.Homotopic.trans_symm _)

/-- There exists `s₁ ∈ (0, 1)` maximizing `‖γ t - γ 0‖`, so `R_{s₁}` lies in the closed left
half-plane `ℝ_{≤ 0} × ℝ`. -/
theorem exists_ratioPath_first_nonpos {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hclosed : γ 0 = γ 1)
    (hinj : Set.InjOn γ (Set.Ico 0 1)) :
    ∃ s₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 1, ratioPath γ s₁ t 0 ≤ 0 := by
  have hcont_norm : ContinuousOn (fun t ↦ ‖γ t - γ 0‖) (Set.Icc 0 1) :=
    (hcont.sub continuousOn_const).norm
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨s₁, hs₁_icc, hs₁_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont_norm
  have hhalf_ne : γ (1 / 2) ≠ γ 0 := fun h ↦ by
    have := hinj ⟨by norm_num, by norm_num⟩ ⟨le_rfl, zero_lt_one⟩ h
    norm_num at this
  have hmax_pos : 0 < ‖γ s₁ - γ 0‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hhalf_ne))
      (hs₁_max ⟨by norm_num, by norm_num⟩)
  have hs₁_ne0 : s₁ ≠ 0 := fun h0 ↦ by
    rw [h0, sub_self, norm_zero] at hmax_pos
    exact lt_irrefl 0 hmax_pos
  have hs₁_ne1 : s₁ ≠ 1 := fun h1 ↦ by
    rw [h1, ← hclosed, sub_self, norm_zero] at hmax_pos
    exact lt_irrefl 0 hmax_pos
  have hs₁_ioo : s₁ ∈ Set.Ioo 0 1 :=
    ⟨lt_of_le_of_ne hs₁_icc.1 hs₁_ne0.symm, lt_of_le_of_ne hs₁_icc.2 hs₁_ne1⟩
  refine ⟨s₁, hs₁_ioo, fun t ht ↦ ?_⟩
  have hst_mem : phiScale s₁ t ∈ Set.Icc 0 1 :=
    ⟨mul_nonneg hs₁_ioo.1.le ht.1,
      (mul_le_of_le_one_right hs₁_ioo.1.le ht.2).trans hs₁_ioo.2.le⟩
  have hdiv : ratioCoordOne γ s₁ t ≤ 1 := (div_le_one hmax_pos).mpr (hs₁_max hst_mem)
  simp only [ratioPath_apply_zero]
  linarith

/-- If `γ` is strongly locally monotone at `γ 0`, there exists `s₂ ∈ (0, 1)` such that `R_{s₂}`
is disjoint from the strict negative quadrant `ℝ_{< 0} × ℝ_{< 0}`. -/
theorem exists_ratioPath_disjoint_negQuadrant {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hclosed : γ 0 = γ 1)
    (hinj : Set.InjOn γ (Set.Ico 0 1)) (hmono : IsStronglyLocallyMonotoneAt γ) :
    ∃ s₂ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ t ∈ Set.Icc 0 1, ¬ (ratioPath γ s₂ t 0 < 0 ∧ ratioPath γ s₂ t 1 < 0) := by
  rcases (isStronglyLocallyMonotoneAt_iff γ).mp hmono with ⟨ε, ⟨hε0, hεhalf⟩, hmono_prop⟩
  set K_param : Set ℝ := Set.Icc ε (1 - ε)
  have hK_ne : K_param.Nonempty := ⟨ε, le_rfl, by linarith⟩
  have hK_sub : K_param ⊆ Set.Icc 0 1 := fun t ht ↦ ⟨hε0.le.trans ht.1, by linarith [ht.2]⟩
  have hK_img_comp : IsCompact ((fun t ↦ ‖γ t - γ 0‖) '' K_param) :=
    isCompact_Icc.image_of_continuousOn ((hcont.mono hK_sub).sub continuousOn_const).norm
  obtain ⟨t_m, ht_m, hm_eq⟩ := hK_img_comp.sInf_mem (hK_ne.image _)
  set m : ℝ := sInf ((fun t ↦ ‖γ t - γ 0‖) '' K_param)
  have hm_pos : 0 < m := by
    rw [← hm_eq]
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_)
    exact (notMem_cyclicArc_image_Ioo_of_mem_Icc hε0 hεhalf.le hinj ht_m)
      ⟨0, ⟨neg_lt_zero.mpr hε0, hε0⟩, (cyclicArc_zero γ).trans h.symm⟩
  set d : ℝ := m / 3
  have hd_pos : 0 < d := by positivity
  have hK_ge : ∀ t ∈ K_param, 3 * d ≤ ‖γ t - γ 0‖ := fun t ht ↦ by
    have hle := csInf_le hK_img_comp.bddBelow (Set.mem_image_of_mem _ ht)
    dsimp only [d, m]
    linarith
  have hsub_1 : Set.Icc (1 - ε) 1 ⊆ Set.Icc 0 1 := fun t ht ↦
    ⟨by linarith [ht.1, hεhalf], ht.2⟩
  have hcont_end : ContinuousOn (fun t ↦ ‖γ t - γ 0‖) (Set.Icc (1 - ε) 1) :=
    ((hcont.mono hsub_1).sub continuousOn_const).norm
  have h1e_ge : 3 * d ≤ ‖γ (1 - ε) - γ 0‖ := hK_ge (1 - ε) ⟨by linarith, le_rfl⟩
  have h_mem_ivt : d ∈ Set.Icc (‖γ 1 - γ 0‖) (‖γ (1 - ε) - γ 0‖) := by
    rw [← hclosed, sub_self, norm_zero]
    exact ⟨hd_pos.le, by linarith⟩
  obtain ⟨s₂, hs₂_icc, hs₂_eq⟩ :=
    intermediate_value_Icc' (by linarith : (1 - ε : ℝ) ≤ 1) hcont_end h_mem_ivt
  dsimp only at hs₂_eq
  have hs₂_ne_left : s₂ ≠ 1 - ε := fun h ↦ by rw [h] at hs₂_eq; linarith
  have hs₂_ne_right : s₂ ≠ 1 := fun h ↦ by
    rw [h, ← hclosed, sub_self, norm_zero] at hs₂_eq
    linarith
  have hs₂_ioo : s₂ ∈ Set.Ioo (1 - ε) 1 :=
    ⟨lt_of_le_of_ne hs₂_icc.1 hs₂_ne_left.symm, lt_of_le_of_ne hs₂_icc.2 hs₂_ne_right⟩
  have hs₂_ioo01 : s₂ ∈ Set.Ioo 0 1 := ⟨by linarith [hs₂_ioo.1, hεhalf], hs₂_ioo.2⟩
  set u₂ : ℝ := s₂ - 1
  have hu₂_neg : u₂ < 0 := sub_neg.mpr hs₂_ioo.2
  have hu₂_ioo : u₂ ∈ Set.Ioo (-ε) ε := ⟨by linarith [hs₂_ioo.1], by linarith [hε0]⟩
  have hcyclic_u₂ : cyclicArc γ u₂ = γ s₂ := by
    rw [cyclicArc_of_neg γ hu₂_neg, show u₂ + 1 = s₂ by ring]
  have hp_ne : γ s₂ ≠ γ 0 := fun h ↦ by
    rw [h, sub_self, norm_zero] at hs₂_eq
    linarith
  have hanti : AntitoneOn (fun u ↦ axisProj (γ 0) (γ s₂) (cyclicArc γ u)) (Set.Ioo (-ε) ε) := by
    rcases (isMonotoneOrAntitoneOn_iff _ _).mp
      (hmono_prop (γ s₂) ⟨⟨u₂, hu₂_ioo, hcyclic_u₂⟩, hp_ne⟩) with hinc | hdec
    · have hcmp := hinc hu₂_ioo ⟨neg_lt_zero.mpr hε0, hε0⟩ hu₂_neg.le
      dsimp only at hcmp
      rw [hcyclic_u₂, axisProj_self, cyclicArc_zero, axisProj_self_right, hs₂_eq] at hcmp
      linarith
    · exact hdec
  refine ⟨s₂, hs₂_ioo01, fun t ht ⟨ht0, ht1⟩ ↦ ?_⟩
  simp only [ratioPath_apply_zero, ratioPath_apply_one, ratioCoordOne_def, ratioCoordTwo_def,
    hs₂_eq] at ht0 ht1
  have hdist0 : ‖γ (phiScale s₂ t) - γ 0‖ < d := (div_lt_one hd_pos).mp (by linarith)
  have hdist1 : ‖γ (phiScale s₂ t) - γ s₂‖ < d := (div_lt_one hd_pos).mp (by linarith)
  set b := γ (phiScale s₂ t)
  have hproj_pos : 0 < axisProj (γ 0) (γ s₂) b := by
    have hsq : ‖b - γ s₂‖ ^ 2 < d ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (b - γ s₂)]) hdist1
    have hid : ‖b - γ s₂‖ ^ 2 =
        ‖b - γ 0‖ ^ 2 - 2 * ⟪b - γ 0, γ s₂ - γ 0⟫_ℝ + ‖γ s₂ - γ 0‖ ^ 2 := by
      rw [show b - γ s₂ = (b - γ 0) - (γ s₂ - γ 0) by abel, norm_sub_sq_real]
    rw [hs₂_eq] at hid
    have hin_pos : 0 < ⟪b - γ 0, γ s₂ - γ 0⟫_ℝ := by nlinarith [sq_nonneg ‖b - γ 0‖]
    rw [axisProj_def, inner_smul_right, hs₂_eq]
    exact mul_pos (inv_pos.mpr hd_pos) hin_pos
  have hproj_lt : axisProj (γ 0) (γ s₂) b < d := by
    rw [axisProj_def, inner_smul_right, hs₂_eq]
    have hcs := real_inner_le_norm (b - γ 0) (γ s₂ - γ 0)
    rw [hs₂_eq] at hcs
    have hlt : d⁻¹ * ⟪b - γ 0, γ s₂ - γ 0⟫_ℝ ≤ d⁻¹ * (‖b - γ 0‖ * d) :=
      mul_le_mul_of_nonneg_left hcs (inv_pos.mpr hd_pos).le
    rw [mul_comm ‖b - γ 0‖ d, ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul] at hlt
    exact lt_of_le_of_lt hlt hdist0
  set r : ℝ := phiScale s₂ t
  have hr_nonneg : 0 ≤ r := mul_nonneg hs₂_ioo01.1.le ht.1
  have hr_le : r ≤ s₂ := mul_le_of_le_one_right hs₂_ioo01.1.le ht.2
  rcases lt_or_ge r ε with hr_lt | hr_ge
  · have hle := hanti ⟨neg_lt_zero.mpr hε0, hε0⟩ ⟨by linarith, hr_lt⟩ hr_nonneg
    dsimp only at hle
    rw [cyclicArc_zero, axisProj_self_right, cyclicArc_of_nonneg γ hr_nonneg] at hle
    exact hproj_pos.not_ge hle
  · rcases le_or_gt r (1 - ε) with hr_le1 | hr_gt1
    · have hge3 := hK_ge r ⟨hr_ge, hr_le1⟩
      linarith
    · set u : ℝ := r - 1
      have hle := hanti (a := u) ⟨by linarith [hr_gt1], by linarith [hr_le, hs₂_ioo.2, hε0]⟩
        hu₂_ioo (by linarith [hr_le])
      dsimp only at hle
      rw [cyclicArc_of_neg γ (by linarith [hr_le, hs₂_ioo.2] : u < 0),
        show u + 1 = r by ring, hcyclic_u₂, axisProj_self, hs₂_eq] at hle
      exact hproj_lt.not_ge hle

private lemma radialToCircleAt_zero_start :
    radialToCircleAt 0 ratioStartPoint = (-1 : Circle) := by
  apply Circle.ext
  apply Complex.ext
  · rw [radialToCircleAt_coe_re]; simp [coe_ratioStartPoint]
  · rw [radialToCircleAt_coe_im]; simp [coe_ratioStartPoint]

private lemma radialToCircleAt_zero_end :
    (radialToCircleAt 0 ratioEndPoint : ℂ) = -Complex.I := by
  apply Complex.ext
  · rw [radialToCircleAt_coe_re]; simp [coe_ratioEndPoint]
  · rw [radialToCircleAt_coe_im]; simp [coe_ratioEndPoint]

private lemma angleChange_ratioPath_first_nonpos {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hinj : Set.InjOn γ (Set.Ico 0 1))
    {s₁ : ℝ} (hs₁ : s₁ ∈ Set.Ioo 0 1) (h0 : ∀ t ∈ Set.Icc 0 1, ratioPath γ s₁ t ≠ 0)
    (hnonpos : ∀ t ∈ Set.Icc 0 1, ratioPath γ s₁ t 0 ≤ 0) :
    Circle.angleChange
      ((ratioPathInPunctured γ hcont hinj hs₁ h0).map (radialToCircleAt 0).continuous) =
      Real.pi / 2 := by
  set α := (ratioPathInPunctured γ hcont hinj hs₁ h0).map (radialToCircleAt 0).continuous
  set β : Path ((-1 : Circle) * radialToCircleAt 0 ratioStartPoint)
      ((-1 : Circle) * radialToCircleAt 0 ratioEndPoint) :=
    (Path.refl (-1 : Circle)).mul α
  have hβ_slit : ∀ t : I, ((β t : Circle) : ℂ) ∈ Complex.slitPlane := fun t ↦ by
    have hre : 0 ≤ ((β t : Circle) : ℂ).re := by
      have hmul : ((β t : Circle) : ℂ) = -((α t : Circle) : ℂ) := by simp [β]
      rw [hmul, Complex.neg_re, neg_nonneg]
      have hα_re := radialToCircleAt_coe_re 0 (ratioPathInPunctured γ hcont hinj hs₁ h0 t)
      change
        ((radialToCircleAt 0 (ratioPathInPunctured γ hcont hinj hs₁ h0 t) : Circle) : ℂ).re ≤ 0
      rw [hα_re, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (hnonpos t t.2) (norm_nonneg _)
    rcases eq_or_lt_of_le hre with hre0 | hre_pos
    · refine Complex.mem_slitPlane_iff.mpr (Or.inr fun him ↦ ?_)
      have hn := Circle.re_sq_add_im_sq (β t)
      rw [← hre0, him] at hn
      norm_num at hn
    · exact Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)
  have hθ_cont : Continuous (fun t : I ↦ Complex.arg ((β t : Circle) : ℂ)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (hβ_slit t))
        (continuous_subtype_val.comp β.continuous).continuousAt
  have hβ0 : ((β 0 : Circle) : ℂ) = 1 := by simp [β, α, radialToCircleAt_zero_start]
  have hβ1 : ((β 1 : Circle) : ℂ) = Complex.I := by simp [β, α, radialToCircleAt_zero_end]
  have hch_β : Circle.angleChange β = Real.pi / 2 := by
    rw [Circle.angleChange_eq_sub β hθ_cont (fun t ↦ Circle.exp_arg (β t)),
      hβ1, hβ0, Complex.arg_I, Complex.arg_one, sub_zero]
  have hch_mul := Circle.angleChange_mul (Path.refl (-1 : Circle)) α
  rw [Circle.angleChange_refl, zero_add] at hch_mul
  exact hch_mul.symm.trans hch_β

private lemma angleChange_ratioPath_disjoint_negQuadrant {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hinj : Set.InjOn γ (Set.Ico 0 1))
    {s₂ : ℝ} (hs₂ : s₂ ∈ Set.Ioo 0 1) (h0 : ∀ t ∈ Set.Icc 0 1, ratioPath γ s₂ t ≠ 0)
    (hquad : ∀ t ∈ Set.Icc 0 1, ¬ (ratioPath γ s₂ t 0 < 0 ∧ ratioPath γ s₂ t 1 < 0)) :
    Circle.angleChange
      ((ratioPathInPunctured γ hcont hinj hs₂ h0).map (radialToCircleAt 0).continuous) =
      -(3 * Real.pi / 2) := by
  set α := (ratioPathInPunctured γ hcont hinj hs₂ h0).map (radialToCircleAt 0).continuous
  set c : Circle := Circle.exp (-(Real.pi / 4))
  set β : Path (c * radialToCircleAt 0 ratioStartPoint) (c * radialToCircleAt 0 ratioEndPoint) :=
    (Path.refl c).mul α
  have hβ_slit : ∀ t : I, ((β t : Circle) : ℂ) ∈ Complex.slitPlane := fun t ↦ by
    refine Complex.mem_slitPlane_iff.mpr ?_
    by_contra! hnot
    rcases hnot with ⟨hre, him⟩
    set p := ratioPathInPunctured γ hcont hinj hs₂ h0 t
    have hcre : ((c : Circle) : ℂ).re = Real.sin (Real.pi / 4) := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_four,
        Real.sin_pi_div_four]
    have hcim : ((c : Circle) : ℂ).im = -Real.sin (Real.pi / 4) := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    have hβ_eq : ((β t : Circle) : ℂ) = (c : ℂ) * ((α t : Circle) : ℂ) := by simp [β]
    have hre' : ((c : ℂ).re * (α t : ℂ).re - (c : ℂ).im * (α t : ℂ).im) ≤ 0 := by
      simpa [hβ_eq, Complex.mul_re] using hre
    have him' : (c : ℂ).re * (α t : ℂ).im + (c : ℂ).im * (α t : ℂ).re = 0 := by
      simpa [hβ_eq, Complex.mul_im] using him
    rw [hcre, hcim] at hre' him'
    have hq_pos : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
    have hre_α : (α t : ℂ).re = (α t : ℂ).im := by nlinarith
    have hα_le : (α t : ℂ).re ≤ 0 := by nlinarith
    have hα_ne : (α t : ℂ).re ≠ 0 := fun hz ↦ by
      have hn := Circle.re_sq_add_im_sq (α t)
      rw [← hre_α, hz] at hn
      norm_num at hn
    have hα_lt : (α t : ℂ).re < 0 := lt_of_le_of_ne hα_le hα_ne
    have him_lt : (α t : ℂ).im < 0 := by linarith
    have hr_pos : 0 < ‖((p.1 0 : ℝ) : ℂ) + ((p.1 1 : ℝ) : ℂ) * Complex.I‖ := by
      rw [norm_pos_iff]
      intro h
      apply (mem_puncturedPlaneTwo_iff p.1).mp p.2
      ext i
      fin_cases i
      · simpa using congrArg Complex.re h
      · simpa using congrArg Complex.im h
    have hre_p : ((radialToCircleAt 0 p : Circle) : ℂ).re =
        p.1 0 / ‖((p.1 0 : ℝ) : ℂ) + ((p.1 1 : ℝ) : ℂ) * Complex.I‖ := by
      simpa only [sub_zero] using radialToCircleAt_coe_re 0 p
    have him_p : ((radialToCircleAt 0 p : Circle) : ℂ).im =
        p.1 1 / ‖((p.1 0 : ℝ) : ℂ) + ((p.1 1 : ℝ) : ℂ) * Complex.I‖ := by
      simpa only [sub_zero] using radialToCircleAt_coe_im 0 p
    have hp0_neg : p.1 0 < 0 :=
      (div_neg_iff.mp (hre_p ▸ hα_lt)).resolve_left (fun h ↦ hr_pos.not_gt h.2) |>.1
    have hp1_neg : p.1 1 < 0 :=
      (div_neg_iff.mp (him_p ▸ him_lt)).resolve_left (fun h ↦ hr_pos.not_gt h.2) |>.1
    exact hquad t t.2 ⟨hp0_neg, hp1_neg⟩
  have hθ_cont : Continuous (fun t : I ↦ Complex.arg ((β t : Circle) : ℂ)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (hβ_slit t))
        (continuous_subtype_val.comp β.continuous).continuousAt
  have harg0 : Complex.arg ((β 0 : Circle) : ℂ) = 3 * Real.pi / 4 := by
    have hexp_pi : Circle.exp Real.pi = (-1 : Circle) :=
      Circle.ext (by rw [Circle.coe_exp, Complex.exp_pi_mul_I]; simp)
    have hexp : Circle.exp (-(Real.pi / 4)) * (-1 : Circle) = Circle.exp (3 * Real.pi / 4) := by
      rw [← hexp_pi, ← Circle.exp_add]
      congr 1
      ring
    have h0' : ((β 0 : Circle) : ℂ) =
        Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      have hcoe := congrArg (fun z : Circle ↦ (z : ℂ)) hexp
      simpa [β, α, c, radialToCircleAt_zero_start, Circle.coe_exp] using hcoe
    rw [h0', Complex.arg_exp_mul_I]
    exact toIocMod_eq_self Real.two_pi_pos |>.mpr
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have harg1 : Complex.arg ((β 1 : Circle) : ℂ) = -(3 * Real.pi / 4) := by
    have hexp_end : radialToCircleAt 0 ratioEndPoint = Circle.exp (-(Real.pi / 2)) := by
      apply Circle.ext
      rw [radialToCircleAt_zero_end, Circle.coe_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
        Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    have hexp : Circle.exp (-(Real.pi / 4)) * Circle.exp (-(Real.pi / 2)) =
        Circle.exp (-(3 * Real.pi / 4)) := by
      rw [← Circle.exp_add]
      congr 1
      ring
    have h1' : ((β 1 : Circle) : ℂ) =
        Complex.exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
      have hcoe := congrArg (fun z : Circle ↦ (z : ℂ)) hexp
      rw [← Circle.coe_exp]
      simpa [β, α, c, hexp_end] using hcoe
    rw [h1', Complex.arg_exp_mul_I]
    exact toIocMod_eq_self Real.two_pi_pos |>.mpr
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hch_β : Circle.angleChange β = -(3 * Real.pi / 2) := by
    rw [Circle.angleChange_eq_sub β hθ_cont (fun t ↦ Circle.exp_arg (β t)), harg1, harg0]
    ring
  have hch_mul := Circle.angleChange_mul (Path.refl c) α
  rw [Circle.angleChange_refl, zero_add] at hch_mul
  exact hch_mul.symm.trans hch_β

/-- If `ratioPath γ s t ≠ 0` for all `s ∈ (0, 1)` and `t ∈ [0, 1]`, and `s₁, s₂ ∈ (0, 1)` satisfy
the conclusions of `exists_ratioPath_first_nonpos` and `exists_ratioPath_disjoint_negQuadrant`,
then `ratioLoop` has winding number `1` around `0` and therefore cannot be freely homotopic
through loops to any constant loop in `puncturedPlaneTwo`. -/
theorem not_freeHomotopic_const_ratioLoop {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hinj : Set.InjOn γ (Set.Ico 0 1))
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo 0 1) (hs₂ : s₂ ∈ Set.Ioo 0 1)
    (h0₁ : ∀ t ∈ Set.Icc 0 1, ratioPath γ s₁ t ≠ 0)
    (h0₂ : ∀ t ∈ Set.Icc 0 1, ratioPath γ s₂ t ≠ 0)
    (hnonpos : ∀ t ∈ Set.Icc 0 1, ratioPath γ s₁ t 0 ≤ 0)
    (hquad : ∀ t ∈ Set.Icc 0 1, ¬ (ratioPath γ s₂ t 0 < 0 ∧ ratioPath γ s₂ t 1 < 0)) :
    ¬ ∃ (y : puncturedPlaneTwo) (F : C(I × I, puncturedPlaneTwo)),
        (∀ t : I, F (0, t) = ratioLoop γ hcont hinj hs₁ hs₂ h0₁ h0₂ t) ∧
          (∀ t : I, F (1, t) = y) ∧ (∀ τ : I, F (τ, 0) = F (τ, 1)) := by
  have hwind : windingNumberAt 0 (ratioLoop γ hcont hinj hs₁ hs₂ h0₁ h0₂) = 1 := by
    rw [ratioLoop_def, windingNumberAt_trans, windingNumberAt_symm,
      windingNumberAt_def, windingNumberAt_def,
      angleChange_ratioPath_first_nonpos hcont hinj hs₁ h0₁ hnonpos,
      angleChange_ratioPath_disjoint_negQuadrant hcont hinj hs₂ h0₂ hquad]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
    ring
  exact not_freeHomotopic_const_of_windingNumberAt_ne_zero 0
    (ratioLoop γ hcont hinj hs₁ hs₂ h0₁ h0₂) (by rw [hwind]; exact one_ne_zero)

/-- Under the hypotheses of `exists_ratioPath_first_nonpos` and
`exists_ratioPath_disjoint_negQuadrant`, `ratioLoop` is not path-homotopic to the constant loop at
`ratioStartPoint` in `puncturedPlaneTwo`. -/
theorem not_nullhomotopic_ratioLoop {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hinj : Set.InjOn γ (Set.Ico 0 1))
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo 0 1) (hs₂ : s₂ ∈ Set.Ioo 0 1)
    (h0₁ : ∀ t ∈ Set.Icc 0 1, ratioPath γ s₁ t ≠ 0)
    (h0₂ : ∀ t ∈ Set.Icc 0 1, ratioPath γ s₂ t ≠ 0)
    (hnonpos : ∀ t ∈ Set.Icc 0 1, ratioPath γ s₁ t 0 ≤ 0)
    (hquad : ∀ t ∈ Set.Icc 0 1, ¬ (ratioPath γ s₂ t 0 < 0 ∧ ratioPath γ s₂ t 1 < 0)) :
    ¬ (ratioLoop γ hcont hinj hs₁ hs₂ h0₁ h0₂).Homotopic (Path.refl ratioStartPoint) := by
  rintro ⟨H⟩
  exact not_freeHomotopic_const_ratioLoop hcont hinj hs₁ hs₂ h0₁ h0₂ hnonpos hquad
    ⟨ratioStartPoint, H.toContinuousMap, fun t ↦ by simp, fun t ↦ by simp, fun τ ↦ by simp⟩

end RatioHomotopy

/-! ### Inscribed equilateral triangles at strongly locally monotone points -/

section MainTheorem

/-- Any Jordan parametrization strongly locally monotone at `γ 0` admits parameters
`s ∈ (0, 1)` and `t ∈ [0, 1]` where `ratioPath γ s t = 0`. -/
theorem exists_ratioPath_eq_zero_of_stronglyLocallyMonotone {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hclosed : γ 0 = γ 1) (hinj : Set.InjOn γ (Set.Ico 0 1))
    (hmono : IsStronglyLocallyMonotoneAt γ) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, ratioPath γ s t = 0 := by
  by_contra! havoid
  obtain ⟨s₁, hs₁, hnonpos⟩ := exists_ratioPath_first_nonpos hcont hclosed hinj
  obtain ⟨s₂, hs₂, hquad⟩ := exists_ratioPath_disjoint_negQuadrant hcont hclosed hinj hmono
  exact not_nullhomotopic_ratioLoop hcont hinj hs₁ hs₂ (havoid s₁ hs₁) (havoid s₂ hs₂)
    hnonpos hquad (nullhomotopic_ratioLoop hcont hinj havoid hs₁ hs₂)

/-- Any Jordan parametrization strongly locally monotone at `γ 0` admits two distinct points
`p, q ∈ (γ '' [0, 1]) \ {γ 0}` forming an equilateral triangle with `γ 0`. -/
theorem exists_inscribed_equilateral_points_of_stronglyLocallyMonotone {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hclosed : γ 0 = γ 1) (hinj : Set.InjOn γ (Set.Ico 0 1))
    (hmono : IsStronglyLocallyMonotoneAt γ) :
    ∃ p ∈ (γ '' Set.Icc 0 1) \ {γ 0}, ∃ q ∈ (γ '' Set.Icc 0 1) \ {γ 0},
      p ≠ q ∧ dist (γ 0) p = dist (γ 0) q ∧ dist (γ 0) p = dist p q := by
  obtain ⟨s, hs, t, ht, hzero⟩ :=
    exists_ratioPath_eq_zero_of_stronglyLocallyMonotone hcont hclosed hinj hmono
  have hp_ne : γ s ≠ γ 0 := fun h ↦ hs.1.ne' (hinj ⟨hs.1.le, hs.2⟩ ⟨le_rfl, zero_lt_one⟩ h)
  have hnorm_pos : 0 < ‖γ s - γ 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_ne)
  have hc0 : ratioCoordOne γ s t = 1 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
    simp only [ratioPath_apply_zero, PiLp.zero_apply] at h0
    linarith
  have hc1 : ratioCoordTwo γ s t = 1 := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hzero
    simp only [ratioPath_apply_one, PiLp.zero_apply] at h1
    linarith
  have hdpq : ‖γ (phiScale s t) - γ 0‖ = ‖γ s - γ 0‖ := by
    simpa [ratioCoordOne_def] using (div_eq_one_iff_eq hnorm_pos.ne').mp hc0
  have hdqp : ‖γ (phiScale s t) - γ s‖ = ‖γ s - γ 0‖ := by
    simpa [ratioCoordTwo_def] using (div_eq_one_iff_eq hnorm_pos.ne').mp hc1
  have hst_mem : phiScale s t ∈ Set.Icc 0 1 :=
    ⟨mul_nonneg hs.1.le ht.1, (mul_le_of_le_one_right hs.1.le ht.2).trans hs.2.le⟩
  have hq_ne0 : γ (phiScale s t) ≠ γ 0 := fun h ↦ by
    rw [h, sub_self, norm_zero] at hdpq
    linarith
  have hq_nep : γ (phiScale s t) ≠ γ s := fun h ↦ by
    rw [h, sub_self, norm_zero] at hdqp
    linarith
  refine ⟨γ s, ⟨Set.mem_image_of_mem γ (Set.Ioo_subset_Icc_self hs), hp_ne⟩,
    γ (phiScale s t), ⟨Set.mem_image_of_mem γ hst_mem, hq_ne0⟩, hq_nep.symm, ?_, ?_⟩
  · rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm, hdpq]
  · rw [dist_comm (γ 0), dist_eq_norm, dist_comm (γ s), dist_eq_norm, hdqp]

private lemma affineIndependent_equilateral_triple {n : ℕ}
    {o p q : EuclideanSpace ℝ (Fin n)} (hp : p ≠ o)
    (hd1 : dist o p = dist o q) (hd2 : dist o p = dist p q) :
    AffineIndependent ℝ ![o, p, q] := by
  let T := EuclideanGeometry.modelEquilateralTriangle 1 zero_lt_one
  refine affineIndependent_of_similar_triangle T ?_
  rw [similar_iff_exists_pos_dist_eq]
  refine ⟨dist o p, dist_pos.mpr hp.symm, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simp
  · rw [EuclideanGeometry.dist_modelEquilateralTriangle_points zero_lt_one hij, mul_one]
    fin_cases i <;> fin_cases j <;> simp_all [dist_comm]

/-- Any Jordan parametrization strongly locally monotone at `γ 0` inscribes a bundled equilateral
triangle with vertex `0` at `γ 0`. -/
theorem exists_inscribed_equilateral_of_stronglyLocallyMonotone {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hclosed : γ 0 = γ 1) (hinj : Set.InjOn γ (Set.Ico 0 1))
    (hmono : IsStronglyLocallyMonotoneAt γ) :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin n)),
      T.Equilateral ∧ T.points 0 = γ 0 ∧ T.points 1 ∈ γ '' Set.Icc 0 1 ∧
        T.points 2 ∈ γ '' Set.Icc 0 1 := by
  obtain ⟨p, ⟨hp_mem, hp_ne⟩, q, ⟨hq_mem, _⟩, -, hd1, hd2⟩ :=
    exists_inscribed_equilateral_points_of_stronglyLocallyMonotone hcont hclosed hinj hmono
  refine ⟨⟨![γ 0, p, q], affineIndependent_equilateral_triple hp_ne hd1 hd2⟩, ?_, rfl, hp_mem,
    hq_mem⟩
  rw [Affine.Triangle.equilateral_iff_dist_01_eq_02_and_dist_01_eq_12]
  exact ⟨hd1, hd2⟩

/-- Set-level main theorem: if `J ⊂ ℝ^n` is strongly locally monotone at `o`, then `o` is a
vertex of an equilateral triangle inscribed in `J`. -/
theorem IsStronglyLocallyMonotoneCurveAt.exists_inscribed_equilateral {n : ℕ}
    {J : Set (EuclideanSpace ℝ (Fin n))} {o : EuclideanSpace ℝ (Fin n)}
    (h : IsStronglyLocallyMonotoneCurveAt J o) :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin n)),
      T.Equilateral ∧ T.points 0 = o ∧ T.points 1 ∈ J ∧ T.points 2 ∈ J := by
  rcases (isStronglyLocallyMonotoneCurveAt_iff J o).mp h with
    ⟨γ, hcont, hclosed, hinj, hrange, h0, hmono⟩
  obtain ⟨T, hTeq, hT0, hT1, hT2⟩ :=
    exists_inscribed_equilateral_of_stronglyLocallyMonotone hcont hclosed hinj hmono
  exact ⟨T, hTeq, hT0.trans h0, hrange ▸ hT1, hrange ▸ hT2⟩

/-- Set-level point-pair variant: if `J ⊂ ℝ^n` is strongly locally monotone at `o`, there exist
distinct `p, q ∈ J \ {o}` forming an equilateral triangle with `o`. -/
theorem IsStronglyLocallyMonotoneCurveAt.exists_inscribed_equilateral_points {n : ℕ}
    {J : Set (EuclideanSpace ℝ (Fin n))} {o : EuclideanSpace ℝ (Fin n)}
    (h : IsStronglyLocallyMonotoneCurveAt J o) :
    ∃ p ∈ J \ {o}, ∃ q ∈ J \ {o}, p ≠ q ∧ dist o p = dist o q ∧ dist o p = dist p q := by
  rcases (isStronglyLocallyMonotoneCurveAt_iff J o).mp h with
    ⟨γ, hcont, hclosed, hinj, hrange, h0, hmono⟩
  rw [← hrange, ← h0]
  exact exists_inscribed_equilateral_points_of_stronglyLocallyMonotone hcont hclosed hinj hmono

/-- Intended-domain 2D witness: the planar unit circle inscribes an equilateral triangle at
`!₂[1, 0]`. -/
theorem exists_inscribed_equilateral_unitCircle :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      T.Equilateral ∧ T.points 0 = !₂[1, 0] ∧
        T.points 1 ∈ unitCircleParam '' Set.Icc 0 1 ∧
        T.points 2 ∈ unitCircleParam '' Set.Icc 0 1 := by
  obtain ⟨T, hTeq, hT0, hT1, hT2⟩ := exists_inscribed_equilateral_of_stronglyLocallyMonotone
    continuous_unitCircleParam.continuousOn (by simp) injOn_unitCircleParam
    isStronglyLocallyMonotoneAt_unitCircleParam
  exact ⟨T, hTeq, hT0.trans unitCircleParam_zero, hT1, hT2⟩

/-- Intended-domain non-planar 3D witness: `twistedCircle3D` inscribes an equilateral triangle
at `!₂[1, 0, 0]`. -/
theorem exists_inscribed_equilateral_twistedCircle3D :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)),
      T.Equilateral ∧ T.points 0 = !₂[1, 0, 0] ∧
        T.points 1 ∈ twistedCircle3D '' Set.Icc 0 1 ∧
        T.points 2 ∈ twistedCircle3D '' Set.Icc 0 1 :=
  isStronglyLocallyMonotoneCurveAt_twistedCircle3D.exists_inscribed_equilateral

end MainTheorem

end Papers.arxiv_2102_03953
