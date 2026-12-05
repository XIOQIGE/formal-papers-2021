module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Connor Paul Wilson,
"On the Baire class of n-Dimensional Boundary Functions", arXiv:2101.12580 (v1),
https://arxiv.org/abs/2101.12580. Original paper copyright (c) 2021 Connor Paul Wilson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import PaperLib.Topology.Path.FirstHit
public import Papers.arxiv_2101_12580.Defs

import PaperLib.Topology.Path.ArcConnected

/-!
# Arc Geometry, Metric Boundary Characterization, and First-Hit Projections

Geometric and metric lemmas for Connor Paul Wilson, *On the Baire class of $n$-Dimensional
Boundary Functions* (`arXiv:2101.12580v1`): strip closures, orientation independence, metric
`ε`-`δ` characterization of `IsBoundaryFunction`, subarc truncation, and parametrization-independent
first-hit projections `arcFirstHitPoint` and `arcInitialSubarc`.
-/

public section

namespace Papers.arxiv_2101_12580

open Filter Function Metric Set Topology
open scoped unitInterval

/-! ### 1. Strip closures, orientation independence, and metric boundary characterization -/

/-- For `1 ≤ n`, `closure (upperHalfPlaneStrip n) = {z : ℂ | 0 ≤ z.im ∧ z.im ≤ (n : ℝ)⁻¹}`. -/
theorem closure_upperHalfPlaneStrip {n : ℕ} (hn : 1 ≤ n) :
    closure (upperHalfPlaneStrip n) = {z : ℂ | 0 ≤ z.im ∧ z.im ≤ (n : ℝ)⁻¹} := by
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (by omega))
  refine Subset.antisymm
    (closure_minimal (fun z hz ↦ ⟨(mem_upperHalfPlaneStrip_iff.mp hz).1.le,
      (mem_upperHalfPlaneStrip_iff.mp hz).2.le⟩)
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)))
    fun z ⟨hz₀, hzn⟩ ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  set m : ℝ := (n : ℝ)⁻¹ / 2
  have hm_pos : 0 < m := half_pos hinv_pos
  have hm_lt : m < (n : ℝ)⁻¹ := half_lt_self hinv_pos
  set s : ℝ := min (1 / 2) (ε / (2 * (|m - z.im| + 1)))
  have hs_pos : 0 < s := by positivity
  have hs_lt_one : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨z + ((s * (m - z.im) : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · rw [mem_upperHalfPlaneStrip_iff]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    constructor <;> nlinarith
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hs_pos]
    have hdenom : 0 < 2 * (|m - z.im| + 1) := by positivity
    calc
      s * |m - z.im| ≤ ε / (2 * (|m - z.im| + 1)) * |m - z.im| :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      _ < ε / (2 * (|m - z.im| + 1)) * (2 * (|m - z.im| + 1)) :=
        mul_lt_mul_of_pos_left (by linarith [abs_nonneg (m - z.im)]) (div_pos hε hdenom)
      _ = ε := div_mul_cancel₀ ε hdenom.ne'

/-- Anti-monotonicity of `closure (upperHalfPlaneStrip n)` for `1 ≤ m ≤ n`. -/
theorem closure_upperHalfPlaneStrip_anti {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    closure (upperHalfPlaneStrip n) ⊆ closure (upperHalfPlaneStrip m) :=
  closure_mono (upperHalfPlaneStrip_anti hm hmn)

/-- Anti-monotonicity of `ArcsMeetInStrip` in `n` for `1 ≤ m ≤ n`. -/
theorem ArcsMeetInStrip.mono_ge {γ₁ γ₂ : Set ℂ} {x₁ x₂ : ℂ} {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (h : ArcsMeetInStrip γ₁ x₁ γ₂ x₂ n) :
    ArcsMeetInStrip γ₁ x₁ γ₂ x₂ m := by
  rw [arcsMeetInStrip_iff] at h ⊢
  obtain ⟨γ₁', γ₂', h₁, hs₁, hc₁, h₂, hs₂, hc₂, hne⟩ := h
  have hanti := closure_upperHalfPlaneStrip_anti hm hmn
  exact ⟨γ₁', γ₂', h₁, hs₁, hc₁.trans hanti, h₂, hs₂, hc₂.trans hanti, hne⟩

/-- Orientation independence of `IsUpperHalfPlaneArcAt` via `Path.symm`. -/
theorem isUpperHalfPlaneArcAt_iff_exists_unoriented_arc {x : ℂ} {γ : Set ℂ} :
    IsUpperHalfPlaneArcAt x γ ↔
      x ∈ frontier UpperHalfPlane.upperHalfPlaneSet ∧
        ∃ (u v : ℂ) (β : Path u v), Function.Injective β ∧ Set.range β = γ ∧
          (x = u ∨ x = v) ∧ γ \ {x} ⊆ UpperHalfPlane.upperHalfPlaneSet := by
  rw [isUpperHalfPlaneArcAt_iff]
  refine ⟨fun ⟨hx, y, α, hinj, hrange, hsub⟩ ↦ ⟨hx, x, y, α, hinj, hrange, Or.inl rfl, hsub⟩, ?_⟩
  rintro ⟨hx, u, v, β, hinj, hrange, rfl | rfl, hsub⟩
  · exact ⟨hx, v, β, hinj, hrange, hsub⟩
  · exact ⟨hx, u, β.symm, (Path.injective_symm_iff β).mpr hinj, β.symm_range.trans hrange, hsub⟩

/-- In a nonempty Hausdorff space (and in particular any nonempty metric space),
path-connectedness coincides with arcwise connectedness: every two distinct points are joined by an
injective path. -/
theorem pathConnectedSpace_iff_forall_ne_exists_injective_path
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [Nonempty Y] :
    PathConnectedSpace Y ↔
      ∀ x y : Y, x ≠ y → ∃ α : Path x y, Function.Injective α := by
  refine ⟨fun _ x y hxy ↦ ?_, fun h ↦ pathConnectedSpace_iff_univ.mpr
    ⟨Classical.arbitrary Y, mem_univ _, fun {y} _ ↦ ?_⟩⟩
  · obtain ⟨α, hα, _⟩ := (PathConnectedSpace.joined x y).somePath.exists_injective_of_ne hxy
    exact ⟨α, hα⟩
  · rcases eq_or_ne (Classical.arbitrary Y) y with hy | hxy
    · exact hy ▸ JoinedIn.refl (mem_univ _)
    · obtain ⟨α, _⟩ := h (Classical.arbitrary Y) y hxy
      exact joinedIn_univ.mpr ⟨α⟩

/-- The basepoint `x` lies in `closure (γ \ {x})`. -/
theorem IsUpperHalfPlaneArcAt.mem_closure_sdiff_singleton {x : ℂ} {γ : Set ℂ}
    (h : IsUpperHalfPlaneArcAt x γ) : x ∈ closure (γ \ {x}) := by
  obtain ⟨_, y, α, hinj, rfl, _⟩ := isUpperHalfPlaneArcAt_iff.mp h
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hcont : α ⁻¹' ball x ε ∈ 𝓝 (0 : I) :=
    α.continuous.continuousAt (isOpen_ball.mem_nhds (by simpa [α.source] using hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hcont
  let t : I := ⟨min (1 / 2) (δ / 2), by positivity, (min_le_left _ _).trans (by norm_num)⟩
  have ht_pos : (0 : ℝ) < t := lt_min (by norm_num) (half_pos hδ)
  have ht_ne : t ≠ 0 := fun h0 ↦ ht_pos.ne' (congrArg Subtype.val h0)
  have ht_ball : t ∈ ball (0 : I) δ := by
    rw [mem_ball, Subtype.dist_eq, Icc.coe_zero, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  exact ⟨α t, ⟨mem_range_self t, fun htx ↦ ht_ne (hinj (htx.trans α.source.symm))⟩,
    dist_comm x (α t) ▸ hball ht_ball⟩

/-- Pulling `𝓝[γ \ {x}] x` back to `↥UpperHalfPlane.upperHalfPlaneSet` is `NeBot`. -/
theorem IsUpperHalfPlaneArcAt.neBot_comap_nhdsWithin {x : ℂ} {γ : Set ℂ}
    (h : IsUpperHalfPlaneArcAt x γ) :
    (Filter.comap (Subtype.val : ↥UpperHalfPlane.upperHalfPlaneSet → ℂ) (𝓝[γ \ {x}] x)).NeBot := by
  have hnhds : (𝓝[γ \ {x}] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp h.mem_closure_sdiff_singleton
  refine Filter.comap_neBot_iff.mpr fun t ht ↦ ?_
  obtain ⟨z, hzt, hzγ⟩ := hnhds.nonempty_of_mem (inter_mem ht self_mem_nhdsWithin)
  exact ⟨⟨z, h.sdiff_subset_upperHalfPlaneSet hzγ⟩, hzt⟩

/-- Metric `ε`-`δ` characterization of curvilinear convergence along an arc at `x`. -/
theorem tendsto_comap_nhdsWithin_arc_iff_metric {Y : Type*} [PseudoMetricSpace Y]
    {f : ↥UpperHalfPlane.upperHalfPlaneSet → Y} {x : ℂ} {γ : Set ℂ} {y₀ : Y}
    (hx : x ∈ frontier UpperHalfPlane.upperHalfPlaneSet) :
    Filter.Tendsto f (Filter.comap Subtype.val (𝓝[γ \ {x}] x)) (𝓝 y₀) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ z : ↥UpperHalfPlane.upperHalfPlaneSet,
        (z : ℂ) ∈ γ → dist (z : ℂ) x < δ → dist (f z) y₀ < ε := by
  have hxim : x.im = 0 := by simpa [frontier_upperHalfPlaneSet] using hx
  have hne_uhp (z : ↥UpperHalfPlane.upperHalfPlaneSet) : (z : ℂ) ≠ x := fun hzx ↦
    z.2.ne' (hzx ▸ hxim)
  constructor
  · intro htend ε hε
    obtain ⟨U, hU, hsub⟩ := Filter.mem_comap.mp (htend (ball_mem_nhds y₀ hε))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    exact ⟨δ, hδ, fun z hzγ hdist ↦ hsub (hball ⟨hdist, hzγ, hne_uhp z⟩)⟩
  · intro hmetric V hV
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨δ, hδ, hδ_spec⟩ := hmetric ε hε
    refine Filter.mem_comap.mpr ⟨ball x δ ∩ (γ \ {x}),
      inter_mem (nhdsWithin_le_nhds (ball_mem_nhds x hδ)) self_mem_nhdsWithin, ?_⟩
    exact fun z ⟨hdist, hzγ, _⟩ ↦ hεV (hδ_spec z hzγ hdist)

/-- Metric `ε`-`δ` characterization of `IsBoundaryFunction` into a `PseudoMetricSpace`. -/
theorem isBoundaryFunction_iff_metric {Y : Type*} [PseudoMetricSpace Y]
    {f : ↥UpperHalfPlane.upperHalfPlaneSet → Y} {E : Set ℂ} {φ : ↥E → Y} :
    IsBoundaryFunction f E φ ↔
      ∀ x : ↥E, ∃ γ : Set ℂ, IsUpperHalfPlaneArcAt (x : ℂ) γ ∧
        ∀ ε > 0, ∃ δ > 0, ∀ z : ↥UpperHalfPlane.upperHalfPlaneSet,
          (z : ℂ) ∈ γ → dist (z : ℂ) (x : ℂ) < δ → dist (f z) (φ x) < ε := by
  rw [isBoundaryFunction_iff]
  exact forall_congr' fun _ ↦ exists_congr fun _ ↦ and_congr_right fun hγ ↦
    tendsto_comap_nhdsWithin_arc_iff_metric hγ.mem_frontier

/-- For `0 < r`, `verticalSegment x r` is an upper-half-plane arc at `(x : ℂ)`. -/
theorem isUpperHalfPlaneArcAt_verticalSegment (x : ℝ) {r : ℝ} (hr : 0 < r) :
    IsUpperHalfPlaneArcAt (x : ℂ) (verticalSegment x r) := by
  refine isUpperHalfPlaneArcAt_iff.mpr
    ⟨ofReal_mem_frontier_upperHalfPlaneSet x, (x : ℂ) + (r : ℂ) * Complex.I,
      { toFun := fun s : I ↦ (x : ℂ) + (((s : ℝ) * r : ℝ) : ℂ) * Complex.I
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }, ?_, ?_, ?_⟩
  · intro s t hst
    exact Subtype.ext (mul_right_cancel₀ hr.ne' (by simpa using congrArg Complex.im hst))
  · ext z
    simp only [mem_range, Path.coe_mk_mk, mem_verticalSegment_iff]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨(s : ℝ) * r, ⟨mul_nonneg s.2.1 hr.le, mul_le_of_le_one_left hr.le s.2.2⟩,
        by push_cast; rfl⟩
    · rintro ⟨t, ⟨ht₀, htr⟩, rfl⟩
      exact ⟨⟨t / r, div_nonneg ht₀ hr.le, div_le_one_of_le₀ htr hr.le⟩,
        congrArg (fun u : ℝ ↦ (x : ℂ) + (u : ℂ) * Complex.I) (div_mul_cancel₀ t hr.ne')⟩
  · rintro z ⟨hz, hzx⟩
    obtain ⟨t, ⟨ht₀, _⟩, rfl⟩ := mem_verticalSegment_iff.mp hz
    change 0 < ((x : ℂ) + (t : ℂ) * Complex.I).im
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    exact lt_of_le_of_ne ht₀ fun ht_zero ↦ hzx (by simp [← ht_zero])

/-- A map continuous on `{z : ℂ | 0 ≤ z.im}` restricts to a boundary function on
`E ⊆ frontier UpperHalfPlane.upperHalfPlaneSet`. -/
theorem isBoundaryFunction_of_continuousOn {Y : Type*} [TopologicalSpace Y]
    {F : ℂ → Y} {E : Set ℂ} (hF : ContinuousOn F {z : ℂ | 0 ≤ z.im})
    (hE : E ⊆ frontier UpperHalfPlane.upperHalfPlaneSet) :
    IsBoundaryFunction (fun z : ↥UpperHalfPlane.upperHalfPlaneSet ↦ F z) E
      (fun x : ↥E ↦ F x) := by
  rw [isBoundaryFunction_iff]
  intro x
  have hxim : (x : ℂ).im = 0 := by simpa [frontier_upperHalfPlaneSet] using hE x.2
  have hx_eq : (((x : ℂ).re : ℝ) : ℂ) = (x : ℂ) :=
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hxim.symm)
  have hγ : IsUpperHalfPlaneArcAt (x : ℂ) (verticalSegment (x : ℂ).re 1) :=
    hx_eq ▸ isUpperHalfPlaneArcAt_verticalSegment (x : ℂ).re zero_lt_one
  refine ⟨verticalSegment (x : ℂ).re 1, hγ, ?_⟩
  have hcont : ContinuousWithinAt F {z : ℂ | 0 ≤ z.im} (x : ℂ) :=
    hF (x : ℂ) (show 0 ≤ (x : ℂ).im by simp [hxim])
  have hmono : 𝓝[verticalSegment (x : ℂ).re 1 \ {(x : ℂ)}] (x : ℂ) ≤
      𝓝[{z : ℂ | 0 ≤ z.im}] (x : ℂ) :=
    nhdsWithin_mono _ fun z hz ↦
      show 0 ≤ z.im from le_of_lt (hγ.sdiff_subset_upperHalfPlaneSet hz)
  exact (hcont.tendsto.mono_left hmono).comp Filter.tendsto_comap

/-- **Subarc truncation**: an arc `γ` at `x` along which `f` tends to `y₀ ∈ W` (`IsOpen W`) admits
an initial subarc `γ' ⊆ γ` inside `{z : ℂ | ‖z - x‖ ≤ 1}` mapping into `W`. -/
theorem IsUpperHalfPlaneArcAt.exists_subarc_subset_closedBall {Y : Type*} [TopologicalSpace Y]
    {f : ↥UpperHalfPlane.upperHalfPlaneSet → Y} {x : ℂ} {γ : Set ℂ} {y₀ : Y} {W : Set Y}
    (hγ : IsUpperHalfPlaneArcAt x γ)
    (hf : Filter.Tendsto f (Filter.comap Subtype.val (𝓝[γ \ {x}] x)) (𝓝 y₀))
    (hW : IsOpen W) (hy₀ : y₀ ∈ W) :
    ∃ γ' : Set ℂ, γ' ⊆ γ ∧ IsUpperHalfPlaneArcAt x γ' ∧
      γ' ⊆ {z : ℂ | ‖z - x‖ ≤ 1} ∧
      Filter.Tendsto f (Filter.comap Subtype.val (𝓝[γ' \ {x}] x)) (𝓝 y₀) ∧
      ∀ z : ↥UpperHalfPlane.upperHalfPlaneSet, (z : ℂ) ∈ γ' → f z ∈ W := by
  have hx := hγ.mem_frontier
  obtain ⟨_, y, α, hinj, rfl, hsub_uhp⟩ := isUpperHalfPlaneArcAt_iff.mp hγ
  obtain ⟨U, hU, hUW⟩ := Filter.mem_comap.mp (hf (hW.mem_nhds hy₀))
  obtain ⟨δ₁, hδ₁, hballU⟩ := Metric.mem_nhdsWithin_iff.mp hU
  set δ : ℝ := min δ₁ 1
  have hδ_pos : 0 < δ := lt_min hδ₁ zero_lt_one
  have hcont : α ⁻¹' ball x δ ∈ 𝓝 (0 : I) :=
    α.continuous.continuousAt (isOpen_ball.mem_nhds (by simpa [α.source] using hδ_pos))
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp hcont
  let t₀ : I := ⟨min (1 / 2) (r / 2), by positivity, (min_le_left _ _).trans (by norm_num)⟩
  have ht₀_pos : (0 : ℝ) < t₀ := lt_min (by norm_num) (half_pos hr)
  have ht₀_ne : (0 : I) ≠ t₀ := fun h0 ↦ ht₀_pos.ne (congrArg Subtype.val h0)
  let α' : Path x (α t₀) := (α.subpath 0 t₀).cast α.source.symm rfl
  have hinj' : Injective α' :=
    (Path.injective_cast_iff _ _ _).mpr ((Path.injective_subpath_iff hinj 0 t₀).mpr ht₀_ne)
  have hrange_ball : ∀ w ∈ range α', w ∈ range α ∧ dist w x < δ := by
    rintro _ ⟨u, rfl⟩
    let s : I := Icc.convexComb 0 t₀ u
    have hs_le : (s : ℝ) ≤ t₀ := by
      simp only [s, Icc.coe_convexComb, Icc.coe_zero, mul_zero, zero_add]
      exact mul_le_of_le_one_left ht₀_pos.le u.2.2
    have hs_ball : s ∈ ball (0 : I) r := by
      rw [mem_ball, Subtype.dist_eq, Icc.coe_zero, Real.dist_eq, sub_zero, abs_of_nonneg s.2.1]
      exact hs_le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr))
    exact ⟨mem_range_self s, hr_ball hs_ball⟩
  have hsub_γ : range α' ⊆ range α := fun w hw ↦ (hrange_ball w hw).1
  have hsdiff_sub : range α' \ {x} ⊆ range α \ {x} := sdiff_le_sdiff_right hsub_γ
  refine ⟨range α', hsub_γ,
    isUpperHalfPlaneArcAt_iff.mpr ⟨hx, α t₀, α', hinj', rfl, hsdiff_sub.trans hsub_uhp⟩, ?_,
    hf.mono_left (Filter.comap_mono (nhdsWithin_mono x hsdiff_sub)), ?_⟩
  · intro w hw
    rw [Set.mem_ofPred_eq, ← dist_eq_norm]
    exact (hrange_ball w hw).2.le.trans (min_le_right _ _)
  · intro z hz
    have hzx : (z : ℂ) ≠ x := by
      intro heq
      have hpos : 0 < (z : ℂ).im := z.2
      have hxim : x.im = 0 := by simpa [frontier_upperHalfPlaneSet] using hx
      exact hpos.ne' (heq ▸ hxim)
    exact hUW (hballU ⟨(hrange_ball z hz).2.trans_le (min_le_left _ _), hsub_γ hz, hzx⟩)

/-! ### 2. Horizontal-line hitting and intrinsic first-hit projection -/

/-- Every upper-half-plane arc `γ` meets `upperHalfPlaneLine n` for all large `n ≥ 1`. -/
theorem exists_nat_inter_upperHalfPlaneLine_nonempty {x : ℂ} {γ : Set ℂ}
    (hγ : IsUpperHalfPlaneArcAt x γ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, (γ ∩ upperHalfPlaneLine n).Nonempty := by
  have hxim : x.im = 0 := hγ.im_eq_zero
  obtain ⟨_, y, α, hinj, rfl, hsub⟩ := isUpperHalfPlaneArcAt_iff.mp hγ
  have hy_pos : 0 < y.im :=
    hsub ⟨α.target_mem_range, (Path.source_ne_target_of_injective hinj).symm⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hy_pos
  refine ⟨N₀ + 1, Nat.le_add_left 1 N₀, fun n hn ↦ ?_⟩
  have hinv_le : (n : ℝ)⁻¹ ≤ y.im :=
    (inv_anti₀ (by positivity : (0 : ℝ) < N₀ + 1) (by exact_mod_cast hn)).trans
      (by simpa [one_div] using hN₀.le)
  obtain ⟨t, _, ht⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : I)) (mem_univ (1 : I))
    (Complex.continuous_im.comp α.continuous).continuousOn
    ⟨show (α 0).im ≤ (n : ℝ)⁻¹ by rw [α.source, hxim]; positivity,
      show (n : ℝ)⁻¹ ≤ (α 1).im by rw [α.target]; exact hinv_le⟩
  exact ⟨α t, mem_range_self t, mem_upperHalfPlaneLine_iff.mpr ht⟩

private lemma exists_initialSubarc_of_path {x y : ℂ} {n : ℕ}
    (hx : x ∈ frontier UpperHalfPlane.upperHalfPlaneSet) (α : Path x y) (hinj : Injective α)
    (hsub : range α \ {x} ⊆ UpperHalfPlane.upperHalfPlaneSet) (hn : 1 ≤ n)
    (hne : (range α ∩ upperHalfPlaneLine n).Nonempty) :
    let t₀ := α.firstHit (isClosed_upperHalfPlaneLine n) hne
    let α₀ : Path x (α t₀) := (α.subpath 0 t₀).cast α.source.symm rfl
    Injective α₀ ∧ IsUpperHalfPlaneArcAt x (range α₀) ∧ range α₀ ⊆ range α ∧
      range α₀ ⊆ closure (upperHalfPlaneStrip n) ∧
      range α₀ ∩ upperHalfPlaneLine n = {α t₀} := by
  intro t₀ α₀
  have hxim : x.im = 0 := by simpa [frontier_upperHalfPlaneSet] using hx
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (by omega))
  have hx_notMem : x ∉ upperHalfPlaneLine n := by
    rw [mem_upperHalfPlaneLine_iff, hxim]; exact hinv_pos.ne
  have ht₀_pos : (0 : I) < t₀ :=
    (α.firstHit_pos_iff (isClosed_upperHalfPlaneLine n) hne).mpr hx_notMem
  have hinj₀ : Injective α₀ :=
    (Path.injective_cast_iff _ _ _).mpr ((Path.injective_subpath_iff hinj 0 t₀).mpr ht₀_pos.ne)
  have hsub_range : range α₀ ⊆ range α := fun _ ⟨u, hu⟩ ↦
    hu ▸ mem_range_self (Icc.convexComb 0 t₀ u)
  have h_arc : IsUpperHalfPlaneArcAt x (range α₀) := isUpperHalfPlaneArcAt_iff.mpr
    ⟨hx, α t₀, α₀, hinj₀, rfl, (sdiff_le_sdiff_right hsub_range).trans hsub⟩
  have h_inter : range α₀ ∩ upperHalfPlaneLine n = {α t₀} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr
      ⟨α₀.target_mem_range, α.firstHit_mem (isClosed_upperHalfPlaneLine n) hne⟩)
    rintro _ ⟨⟨u, rfl⟩, hu_line⟩
    have hu1 := (α.subpath_zero_firstHit_mem_iff
      (isClosed_upperHalfPlaneLine n) hne hx_notMem u).mp hu_line
    subst hu1; simp [α₀]
  have h_strip : range α₀ ⊆ closure (upperHalfPlaneStrip n) := by
    rw [closure_upperHalfPlaneStrip hn]
    rintro _ ⟨u, rfl⟩
    let s : I := Icc.convexComb 0 t₀ u
    have hs_eq : α₀ u = α s := rfl
    rw [hs_eq]
    refine ⟨h_arc.im_nonneg (hs_eq ▸ mem_range_self u), ?_⟩
    have hs_le : s ≤ t₀ := by
      rw [← Subtype.coe_le_coe]
      simp only [s, Icc.coe_convexComb, Icc.coe_zero, mul_zero, zero_add]
      exact mul_le_of_le_one_left (Subtype.coe_lt_coe.mpr ht₀_pos).le u.2.2
    rcases eq_or_lt_of_le hs_le with hst₀ | hs_lt
    · rw [hst₀]
      exact (mem_upperHalfPlaneLine_iff.mp (α.firstHit_mem (isClosed_upperHalfPlaneLine n) hne)).le
    · by_contra! hgt
      obtain ⟨r, ⟨_, hrs⟩, hr_im⟩ :=
        intermediate_value_Icc (Subtype.coe_le_coe.mp s.2.1 : (0 : I) ≤ s)
          (Complex.continuous_im.comp α.continuous).continuousOn
          ⟨show (α 0).im ≤ (n : ℝ)⁻¹ by rw [α.source, hxim]; positivity, hgt.le⟩
      exact α.notMem_of_lt_firstHit (isClosed_upperHalfPlaneLine n) hne (hrs.trans_lt hs_lt)
        (mem_upperHalfPlaneLine_iff.mpr hr_im)
  exact ⟨hinj₀, h_arc, hsub_range, h_strip, h_inter⟩

/-- Reparametrization invariance of `Path.firstHit` between injective paths sharing range. -/
theorem firstHit_arcReparamHomeomorph_eq {X : Type*} [TopologicalSpace X] [T2Space X]
    {x y : X} {α₁ α₂ : Path x y} (hα₁ : Injective α₁) (hα₂ : Injective α₂)
    (hrange : range α₁ = range α₂) {F : Set X} (hF : IsClosed F)
    (hne₁ : (range α₁ ∩ F).Nonempty)
    (hne₂ : (range α₂ ∩ F).Nonempty := hrange ▸ hne₁) :
    Path.arcReparamHomeomorph hα₁ hα₂ hrange (α₂.firstHit hF hne₂) = α₁.firstHit hF hne₁ := by
  let φ := Path.arcReparamHomeomorph hα₁ hα₂ hrange
  have hmono : StrictMono φ := Path.strictMono_arcReparamHomeomorph hα₁ hα₂ hrange
  symm
  rw [α₁.firstHit_eq_iff hF hne₁]
  refine ⟨Path.apply_arcReparamHomeomorph hα₁ hα₂ hrange _ ▸ α₂.firstHit_mem hF hne₂, fun s hs ↦ ?_⟩
  have hsymm_lt : φ.symm s < α₂.firstHit hF hne₂ := by
    by_contra! hge
    exact hs.not_ge ((hmono.monotone hge).trans_eq (φ.apply_symm_apply s))
  have heval : α₁ s = α₂ (φ.symm s) := by
    rw [← Path.apply_arcReparamHomeomorph hα₁ hα₂ hrange (φ.symm s)]
    exact congrArg α₁ (φ.apply_symm_apply s).symm
  exact heval ▸ α₂.notMem_of_lt_firstHit hF hne₂ hsymm_lt

section FirstHitProjection
variable {x : ℂ} {γ : Set ℂ} {n : ℕ}

/-- Existence of a canonical first-hit point and initial subarc on `upperHalfPlaneLine n`. -/
theorem exists_initialSubarc_upperHalfPlaneLine (hγ : IsUpperHalfPlaneArcAt x γ) (hn : 1 ≤ n)
    (hne : (γ ∩ upperHalfPlaneLine n).Nonempty) :
    ∃ p : ℂ, ∃ γ' : Set ℂ,
      IsUpperHalfPlaneArcAt x γ' ∧ γ' ⊆ γ ∧ γ' ⊆ closure (upperHalfPlaneStrip n) ∧
      γ' ∩ upperHalfPlaneLine n = {p} ∧ ∃ α₀ : Path x p, Injective α₀ ∧ range α₀ = γ' := by
  obtain ⟨_, y, α, hinj, rfl, hsub⟩ := isUpperHalfPlaneArcAt_iff.mp hγ
  obtain ⟨hinj₀, h_arc, hsub_range, h_strip, h_inter⟩ :=
    exists_initialSubarc_of_path hγ.mem_frontier α hinj hsub hn hne
  exact ⟨_, _, h_arc, hsub_range, h_strip, h_inter, _, hinj₀, rfl⟩

/-- The canonical first point of `upperHalfPlaneLine n` (`1 ≤ n`) reached along `γ` from `x`. -/
noncomputable def arcFirstHitPoint (hγ : IsUpperHalfPlaneArcAt x γ) (hn : 1 ≤ n)
    (hne : (γ ∩ upperHalfPlaneLine n).Nonempty) : ℂ :=
  (exists_initialSubarc_upperHalfPlaneLine hγ hn hne).choose

/-- The canonical initial subarc of `γ` from `x` up to `arcFirstHitPoint hγ hn hne`. -/
noncomputable def arcInitialSubarc (hγ : IsUpperHalfPlaneArcAt x γ) (hn : 1 ≤ n)
    (hne : (γ ∩ upperHalfPlaneLine n).Nonempty) : Set ℂ :=
  (exists_initialSubarc_upperHalfPlaneLine hγ hn hne).choose_spec.choose

theorem arcFirstHitPoint_def (hγ : IsUpperHalfPlaneArcAt x γ) (hn : 1 ≤ n)
    (hne : (γ ∩ upperHalfPlaneLine n).Nonempty) :
    arcFirstHitPoint hγ hn hne =
      (exists_initialSubarc_upperHalfPlaneLine hγ hn hne).choose := by rfl
theorem arcInitialSubarc_def (hγ : IsUpperHalfPlaneArcAt x γ) (hn : 1 ≤ n)
    (hne : (γ ∩ upperHalfPlaneLine n).Nonempty) :
    arcInitialSubarc hγ hn hne =
      (exists_initialSubarc_upperHalfPlaneLine hγ hn hne).choose_spec.choose := by rfl
theorem isUpperHalfPlaneArcAt_arcInitialSubarc (hγ : IsUpperHalfPlaneArcAt x γ) (hn : 1 ≤ n)
    (hne : (γ ∩ upperHalfPlaneLine n).Nonempty) :
    IsUpperHalfPlaneArcAt x (arcInitialSubarc hγ hn hne) :=
  (exists_initialSubarc_upperHalfPlaneLine hγ hn hne).choose_spec.choose_spec.1
theorem arcInitialSubarc_subset (hγ : IsUpperHalfPlaneArcAt x γ) (hn : 1 ≤ n)
    (hne : (γ ∩ upperHalfPlaneLine n).Nonempty) : arcInitialSubarc hγ hn hne ⊆ γ :=
  (exists_initialSubarc_upperHalfPlaneLine hγ hn hne).choose_spec.choose_spec.2.1
theorem arcInitialSubarc_subset_closure_upperHalfPlaneStrip (hγ : IsUpperHalfPlaneArcAt x γ)
    (hn : 1 ≤ n) (hne : (γ ∩ upperHalfPlaneLine n).Nonempty) :
    arcInitialSubarc hγ hn hne ⊆ closure (upperHalfPlaneStrip n) :=
  (exists_initialSubarc_upperHalfPlaneLine hγ hn hne).choose_spec.choose_spec.2.2.1
theorem arcInitialSubarc_inter_upperHalfPlaneLine (hγ : IsUpperHalfPlaneArcAt x γ) (hn : 1 ≤ n)
    (hne : (γ ∩ upperHalfPlaneLine n).Nonempty) :
    arcInitialSubarc hγ hn hne ∩ upperHalfPlaneLine n = {arcFirstHitPoint hγ hn hne} :=
  (exists_initialSubarc_upperHalfPlaneLine hγ hn hne).choose_spec.choose_spec.2.2.2.1
theorem exists_path_arcInitialSubarc (hγ : IsUpperHalfPlaneArcAt x γ) (hn : 1 ≤ n)
    (hne : (γ ∩ upperHalfPlaneLine n).Nonempty) :
    ∃ α₀ : Path x (arcFirstHitPoint hγ hn hne),
      Injective α₀ ∧ range α₀ = arcInitialSubarc hγ hn hne :=
  (exists_initialSubarc_upperHalfPlaneLine hγ hn hne).choose_spec.choose_spec.2.2.2.2

theorem arcFirstHitPoint_mem_arcInitialSubarc (hγ : IsUpperHalfPlaneArcAt x γ) (hn : 1 ≤ n)
    (hne : (γ ∩ upperHalfPlaneLine n).Nonempty) :
    arcFirstHitPoint hγ hn hne ∈ arcInitialSubarc hγ hn hne := by
  have hmem : arcFirstHitPoint hγ hn hne ∈ {arcFirstHitPoint hγ hn hne} := mem_singleton _
  rw [← arcInitialSubarc_inter_upperHalfPlaneLine hγ hn hne] at hmem; exact hmem.1

theorem arcFirstHitPoint_mem (hγ : IsUpperHalfPlaneArcAt x γ) (hn : 1 ≤ n)
    (hne : (γ ∩ upperHalfPlaneLine n).Nonempty) : arcFirstHitPoint hγ hn hne ∈ γ :=
  arcInitialSubarc_subset hγ hn hne (arcFirstHitPoint_mem_arcInitialSubarc hγ hn hne)

theorem arcFirstHitPoint_mem_upperHalfPlaneLine (hγ : IsUpperHalfPlaneArcAt x γ) (hn : 1 ≤ n)
    (hne : (γ ∩ upperHalfPlaneLine n).Nonempty) :
    arcFirstHitPoint hγ hn hne ∈ upperHalfPlaneLine n := by
  have hmem : arcFirstHitPoint hγ hn hne ∈ {arcFirstHitPoint hγ hn hne} := mem_singleton _
  rw [← arcInitialSubarc_inter_upperHalfPlaneLine hγ hn hne] at hmem; exact hmem.2

@[simp, grind =]
theorem im_arcFirstHitPoint (hγ : IsUpperHalfPlaneArcAt x γ) (hn : 1 ≤ n)
    (hne : (γ ∩ upperHalfPlaneLine n).Nonempty) :
    (arcFirstHitPoint hγ hn hne).im = (n : ℝ)⁻¹ :=
  mem_upperHalfPlaneLine_iff.mp (arcFirstHitPoint_mem_upperHalfPlaneLine hγ hn hne)

theorem norm_arcFirstHitPoint_sub_le_one (hγ : IsUpperHalfPlaneArcAt x γ) (hn : 1 ≤ n)
    (hne : (γ ∩ upperHalfPlaneLine n).Nonempty) (hnorm : γ ⊆ {z : ℂ | ‖z - x‖ ≤ 1}) :
    ‖arcFirstHitPoint hγ hn hne - x‖ ≤ 1 :=
  hnorm (arcFirstHitPoint_mem hγ hn hne)

private lemma firstHit_param_spec {y : ℂ} (hγ : IsUpperHalfPlaneArcAt x γ) (hn : 1 ≤ n)
    (hne : (γ ∩ upperHalfPlaneLine n).Nonempty) (α : Path x y) (hα : Injective α)
    (hrange : range α = γ) (hne' : (range α ∩ upperHalfPlaneLine n).Nonempty) :
    arcFirstHitPoint hγ hn hne = α (α.firstHit (isClosed_upperHalfPlaneLine n) hne') ∧
      arcInitialSubarc hγ hn hne =
        range (α.subpath 0 (α.firstHit (isClosed_upperHalfPlaneLine n) hne')) := by
  obtain ⟨α₀, hinj₀, hrange₀⟩ := exists_path_arcInitialSubarc hγ hn hne
  have hsub : range α₀ ⊆ range α := by
    rw [hrange, hrange₀]; exact arcInitialSubarc_subset hγ hn hne
  let ψ : I → I := fun u ↦ (α.rangeHomeomorph hα).symm ⟨α₀ u, hsub (mem_range_self u)⟩
  have hψ_cont : Continuous ψ :=
    (α.rangeHomeomorph hα).symm.continuous.comp (α₀.continuous.subtype_mk _)
  have hαψ : ∀ u, α (ψ u) = α₀ u := fun u ↦
    α.apply_rangeHomeomorph_symm hα ⟨α₀ u, hsub (mem_range_self u)⟩
  have hψ_inj : Injective ψ := fun u v huv ↦ hinj₀ (by rw [← hαψ, ← hαψ, huv])
  have hψ0 : ψ 0 = 0 := hα (by rw [hαψ, α₀.source, α.source])
  set t₁ := ψ 1
  have hrange_ψ : range ψ = Icc 0 t₁ := by
    refine Subset.antisymm ?_
      ((hψ0 ▸ intermediate_value_Icc (zero_le_one' I) hψ_cont.continuousOn).trans
        (image_subset_range ψ _))
    rintro _ ⟨u, rfl⟩
    refine ⟨(ψ u).2.1, ?_⟩
    by_contra! hgt
    obtain ⟨v, ⟨_, hvu⟩, hψv⟩ :=
      intermediate_value_Icc (Subtype.coe_le_coe.mp u.2.1 : (0 : I) ≤ u) hψ_cont.continuousOn
        ⟨show ψ 0 ≤ t₁ by rw [hψ0]; exact Subtype.coe_le_coe.mp t₁.2.1, hgt.le⟩
    have hv1 : v = 1 := hψ_inj hψv; subst hv1
    have hu1 : u = 1 := le_antisymm (Subtype.coe_le_coe.mp u.2.2) hvu; subst hu1
    exact hgt.false
  have hp_eq : α t₁ = arcFirstHitPoint hγ hn hne := by simpa [t₁, α₀.target] using hαψ 1
  set t₀ := α.firstHit (isClosed_upperHalfPlaneLine n) hne'
  have ht₀_range : t₀ ∈ range ψ := by
    rw [hrange_ψ]
    exact ⟨t₀.2.1, α.firstHit_le_of_mem (isClosed_upperHalfPlaneLine n) hne'
      (hp_eq.symm ▸ arcFirstHitPoint_mem_upperHalfPlaneLine hγ hn hne)⟩
  obtain ⟨u₀, hu₀⟩ := ht₀_range
  have hmem_inter : α t₀ ∈ arcInitialSubarc hγ hn hne ∩ upperHalfPlaneLine n :=
    ⟨hrange₀ ▸ ⟨u₀, (hαψ u₀).symm.trans (congrArg α hu₀)⟩,
      α.firstHit_mem (isClosed_upperHalfPlaneLine n) hne'⟩
  rw [arcInitialSubarc_inter_upperHalfPlaneLine hγ hn hne, mem_singleton_iff] at hmem_inter
  have ht₁_eq : t₁ = t₀ := hα (hp_eq.trans hmem_inter.symm)
  refine ⟨hmem_inter.symm, ?_⟩
  have hx_notMem : x ∉ upperHalfPlaneLine n := by
    rw [mem_upperHalfPlaneLine_iff, hγ.im_eq_zero]
    exact (inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (by omega) : (0 : ℝ) < n)).ne
  have ht₀_pos : (0 : ℝ) < t₀ := Subtype.coe_lt_coe.mpr
    ((α.firstHit_pos_iff (isClosed_upperHalfPlaneLine n) hne').mpr hx_notMem)
  rw [← hrange₀]
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    have hw_le : (ψ w : ℝ) ≤ t₀ := (ht₁_eq ▸ hrange_ψ ▸ mem_range_self w).2
    refine ⟨⟨(ψ w : ℝ) / t₀, div_nonneg (ψ w).2.1 t₀.2.1, div_le_one_of_le₀ hw_le t₀.2.1⟩, ?_⟩
    rw [← hαψ w]
    exact congrArg α
      (Subtype.ext (by simp [Icc.coe_convexComb, div_mul_cancel₀ (ψ w : ℝ) ht₀_pos.ne']))
  · rintro ⟨u, rfl⟩
    have hcc_mem : Icc.convexComb 0 t₀ u ∈ range ψ := by
      rw [hrange_ψ, ht₁_eq]
      refine ⟨(Icc.convexComb 0 t₀ u).2.1, Subtype.coe_le_coe.mp ?_⟩
      simp only [Icc.coe_convexComb, Icc.coe_zero, mul_zero, zero_add]
      exact mul_le_of_le_one_left ht₀_pos.le u.2.2
    obtain ⟨w, hw⟩ := hcc_mem
    exact ⟨w, (hαψ w).symm.trans (congrArg α hw)⟩

/-- Parametrization independence of `arcFirstHitPoint`. -/
theorem arcFirstHitPoint_eq_apply_firstHit {y : ℂ} (hγ : IsUpperHalfPlaneArcAt x γ) (hn : 1 ≤ n)
    (hne : (γ ∩ upperHalfPlaneLine n).Nonempty)
    (α : Path x y) (hα : Injective α) (hrange : range α = γ)
    (hne' : (range α ∩ upperHalfPlaneLine n).Nonempty := hrange.symm ▸ hne) :
    arcFirstHitPoint hγ hn hne = α (α.firstHit (isClosed_upperHalfPlaneLine n) hne') :=
  (firstHit_param_spec hγ hn hne α hα hrange hne').1

/-- Parametrization independence of `arcInitialSubarc`. -/
theorem arcInitialSubarc_eq_range_subpath_firstHit {y : ℂ} (hγ : IsUpperHalfPlaneArcAt x γ)
    (hn : 1 ≤ n) (hne : (γ ∩ upperHalfPlaneLine n).Nonempty)
    (α : Path x y) (hα : Injective α) (hrange : range α = γ)
    (hne' : (range α ∩ upperHalfPlaneLine n).Nonempty := hrange.symm ▸ hne) :
    arcInitialSubarc hγ hn hne =
      range (α.subpath 0 (α.firstHit (isClosed_upperHalfPlaneLine n) hne')) :=
  (firstHit_param_spec hγ hn hne α hα hrange hne').2

end FirstHitProjection

end Papers.arxiv_2101_12580

end
