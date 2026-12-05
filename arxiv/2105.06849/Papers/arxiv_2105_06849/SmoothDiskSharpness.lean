module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Ben-Shaul, Shai Dekel, "Sparsity-Probe:
   Analysis tool for Deep Learning Models", arXiv:2105.06849 (v1),
   https://arxiv.org/abs/2105.06849. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06849.SeparabilityAndWavelets
public import Papers.arxiv_2105_06849.SmoothSeparator2D
public import Papers.arxiv_2105_06849.SparsityAndIndices

/-!
# Sharpness of Smooth-Curve $\tau$-Sparsity and Exact Critical Indices on a 2D Disk

This module proves the sharpness direction $N_\tau(f, \mathcal{T}_I) = \infty$ for $0 < \tau \le 1$
and the exact threshold equivalence $N_\tau(f, \mathcal{T}_I) < \infty \iff \tau > 1$ on the smooth
benchmark disk $\overline{B}((1/2, 1/2), 1/4) \subset [0, 1]^2$ for the non-adaptive isotropic
dyadic partition tree $\mathcal{T}_I$, together with the exact evaluations $\tau^* = 1$ and
$\alpha^* = 1/2$ in Ben-Shaul and Dekel (`arXiv:2105.06849v1`).

## Main declarations

* `Papers.arxiv_2105_06849.benchmarkCenter`, `Papers.arxiv_2105_06849.benchmarkDisk`,
  `Papers.arxiv_2105_06849.benchmarkDiskIndicator`: closed disk of radius $1/4$ centered at
  $(1/2, 1/2)$ inside `unitCube 2` and its indicator function.
* `Papers.arxiv_2105_06849.tauSparsity_benchmarkDisk_one_eq_top`,
  `Papers.arxiv_2105_06849.tauSparsity_benchmarkDisk_eq_top_of_le_one`: divergence of
  `treeTauSparsity` on `isotropicDyadicTree` for all $0 < \tau \le 1$.
* `Papers.arxiv_2105_06849.tauSparsity_benchmarkDisk_lt_top_iff`,
  `Papers.arxiv_2105_06849.forestTauSparsity_benchmarkDisk_lt_top_iff`: exact characterization
  `N_τ < ⊤ ↔ 1 < τ` for `0 < τ`.
* `Papers.arxiv_2105_06849.transitionIndex_benchmarkDisk_isotropicDyadicTree`,
  `Papers.arxiv_2105_06849.alphaScore_benchmarkDisk_isotropicDyadicTree`,
  `Papers.arxiv_2105_06849.benchmarkDisk_joint_nonvacuity`: exact evaluations `τ* = 1`,
  `α* = 1 / 2`, and joint non-vacuity inside `unitCube 2`.

## Source correspondence

* `SIMODS_main.tex`, Section 3.2.1–3.2.2, lines 315–331 (``,
  ``), Section 4.2, lines 405–412 (``), and Appendix A,
  lines 645–653 ($N_\tau(f, \mathcal{T}_I) < \infty \iff \tau > 1$, line 651).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_06849

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Benchmark Smooth Disk Inside `[0, 1]^2` -/

/-- Center point `(1 / 2, 1 / 2)` of the two-dimensional unit square `unitCube 2`. -/
noncomputable def benchmarkCenter : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)

theorem benchmarkCenter_def : benchmarkCenter = WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ) := by rfl

@[simp] theorem benchmarkCenter_apply (i : Fin 2) : benchmarkCenter i = 1 / 2 := by rfl

/-- Closed Euclidean disk of radius `1 / 4` centered at `(1 / 2, 1 / 2)` inside `unitCube 2`. -/
noncomputable def benchmarkDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall benchmarkCenter (1 / 4)

theorem benchmarkDisk_def : benchmarkDisk = Metric.closedBall benchmarkCenter (1 / 4) := by rfl

@[simp, grind =]
theorem mem_benchmarkDisk {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ benchmarkDisk ↔ dist x benchmarkCenter ≤ 1 / 4 := by rfl

/-- Indicator function `1_{benchmarkDisk} : ℝ^2 → ℝ` of `benchmarkDisk`. -/
noncomputable def benchmarkDiskIndicator : EuclideanSpace ℝ (Fin 2) → ℝ :=
  benchmarkDisk.indicator fun _ ↦ (1 : ℝ)

theorem benchmarkDiskIndicator_def :
    benchmarkDiskIndicator = benchmarkDisk.indicator fun _ ↦ (1 : ℝ) := by rfl

@[simp]
theorem benchmarkDiskIndicator_apply (x : EuclideanSpace ℝ (Fin 2)) :
    benchmarkDiskIndicator x = benchmarkDisk.indicator (fun _ ↦ (1 : ℝ)) x := by rfl

/-- The closed disk `benchmarkDisk` is contained in `unitCube 2`. -/
theorem benchmarkDisk_subset_unitCube : benchmarkDisk ⊆ unitCube 2 := fun x hx ↦ by
  rw [mem_benchmarkDisk, dist_eq_norm] at hx
  refine mem_unitCube.mpr fun i ↦ ?_
  have hi : |x i - 1 / 2| ≤ 1 / 4 := by
    simpa [benchmarkCenter_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (x - benchmarkCenter) i).trans hx
  exact ⟨by linarith [(abs_le.mp hi).1], by linarith [(abs_le.mp hi).2]⟩

/-- The closed disk `benchmarkDisk` is a compact domain with smooth (`C^∞`) boundary in `ℝ^2`. -/
theorem isCompactSmoothDomain_benchmarkDisk :
    TauCeti.PDE.IsCompactSmoothDomain benchmarkDisk :=
  TauCeti.PDE.isCompactSmoothDomain_closedBall benchmarkCenter (by norm_num)

private lemma measurableSet_benchmarkDisk : MeasurableSet benchmarkDisk :=
  Metric.isClosed_closedBall.measurableSet

/-! ### 2. Upper-Right Circular Arc and Algebraic Chord-Slope Bounds -/

private noncomputable def upperArc (x : ℝ) : ℝ :=
  1 / 2 + Real.sqrt ((1 / 4 : ℝ) ^ 2 - (x - 1 / 2) ^ 2)

private lemma sqrt_arc_bounds {x : ℝ} (hx : x ∈ Icc (17 / 32 : ℝ) (18 / 32)) :
    3 / 16 ≤ Real.sqrt ((1 / 4 : ℝ) ^ 2 - (x - 1 / 2) ^ 2) ∧
      Real.sqrt ((1 / 4 : ℝ) ^ 2 - (x - 1 / 2) ^ 2) ≤ 1 / 4 := by
  have hlo : (3 / 16 : ℝ) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 - (x - 1 / 2) ^ 2 := by nlinarith [hx.1, hx.2]
  have hhi : (1 / 4 : ℝ) ^ 2 - (x - 1 / 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [hx.1, hx.2]
  exact ⟨by simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 / 16)] using Real.sqrt_le_sqrt hlo,
    by simpa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 4)] using Real.sqrt_le_sqrt hhi⟩

private lemma upperArc_bounds {x : ℝ} (hx : x ∈ Icc (17 / 32 : ℝ) (18 / 32)) :
    11 / 16 ≤ upperArc x ∧ upperArc x ≤ 3 / 4 := by
  obtain ⟨hlo, hhi⟩ := sqrt_arc_bounds hx
  dsimp [upperArc]; exact ⟨by linarith, by linarith⟩

private lemma upperArc_chord_bounds {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc (17 / 32 : ℝ) (18 / 32))
    (hx₂ : x₂ ∈ Icc (17 / 32 : ℝ) (18 / 32)) (hle : x₁ ≤ x₂) :
    (1 / 8) * (x₂ - x₁) ≤ upperArc x₁ - upperArc x₂ ∧
      upperArc x₁ - upperArc x₂ ≤ (1 / 3) * (x₂ - x₁) := by
  let s₁ : ℝ := Real.sqrt ((1 / 4 : ℝ) ^ 2 - (x₁ - 1 / 2) ^ 2)
  let s₂ : ℝ := Real.sqrt ((1 / 4 : ℝ) ^ 2 - (x₂ - 1 / 2) ^ 2)
  have hs₁ : 3 / 16 ≤ s₁ ∧ s₁ ≤ 1 / 4 := sqrt_arc_bounds hx₁
  have hs₂ : 3 / 16 ≤ s₂ ∧ s₂ ≤ 1 / 4 := sqrt_arc_bounds hx₂
  have hs₁_sq : s₁ ^ 2 = (1 / 4 : ℝ) ^ 2 - (x₁ - 1 / 2) ^ 2 :=
    Real.sq_sqrt (by nlinarith [hx₁.1, hx₁.2])
  have hs₂_sq : s₂ ^ 2 = (1 / 4 : ℝ) ^ 2 - (x₂ - 1 / 2) ^ 2 :=
    Real.sq_sqrt (by nlinarith [hx₂.1, hx₂.2])
  have hprod : (upperArc x₁ - upperArc x₂) * (s₁ + s₂) = (x₂ - x₁) * (x₁ + x₂ - 1) := by
    calc (upperArc x₁ - upperArc x₂) * (s₁ + s₂)
        = s₁ ^ 2 - s₂ ^ 2 := by dsimp [upperArc, s₁, s₂]; ring
      _ = (x₂ - x₁) * (x₁ + x₂ - 1) := by rw [hs₁_sq, hs₂_sq]; ring
  have hnn : 0 ≤ upperArc x₁ - upperArc x₂ := by nlinarith [hx₁.1, hx₂.2, hle, hs₁.1, hs₂.1, hprod]
  exact ⟨by nlinarith [hx₁.1, hle, hs₁.2, hs₂.2, hnn, hprod],
    by nlinarith [hx₂.2, hle, hs₁.1, hs₂.1, hnn, hprod]⟩

private lemma upperArc_antitone {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc (17 / 32 : ℝ) (18 / 32))
    (hx₂ : x₂ ∈ Icc (17 / 32 : ℝ) (18 / 32)) (hle : x₁ ≤ x₂) : upperArc x₂ ≤ upperArc x₁ := by
  linarith [(upperArc_chord_bounds hx₁ hx₂ hle).1]

private lemma mem_benchmarkDisk_iff_le_upperArc {p : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : p 0 ∈ Icc (17 / 32 : ℝ) (18 / 32)) (hp₁ : 1 / 2 ≤ p 1) :
    p ∈ benchmarkDisk ↔ p 1 ≤ upperArc (p 0) := by
  let R : ℝ := (1 / 4 : ℝ) ^ 2 - (p 0 - 1 / 2) ^ 2
  have hR : 0 ≤ R := by dsimp [R]; nlinarith [hp₀.1, hp₀.2]
  have hsq : p ∈ benchmarkDisk ↔ (p 0 - 1 / 2) ^ 2 + (p 1 - 1 / 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [mem_benchmarkDisk, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [benchmarkCenter_apply, sq]
  rw [hsq, show (p 0 - 1 / 2) ^ 2 + (p 1 - 1 / 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 ↔ (p 1 - 1 / 2) ^ 2 ≤ R
    by dsimp [R]; constructor <;> intro h <;> linarith,
    ← Real.sq_sqrt hR, sq_le_sq₀ (by linarith) (Real.sqrt_nonneg R)]
  dsimp [upperArc, R]; constructor <;> intro h <;> linarith

/-! ### 3. Coordinate Rectangles, Dyadic Child Enclosures, and Indicator Wavelet Norm -/

private def openRect (a₀ b₀ a₁ b₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Ioo a₀ b₀ ∧ p 1 ∈ Ioo a₁ b₁}

private def closedRect (a₀ b₀ a₁ b₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Icc a₀ b₀ ∧ p 1 ∈ Icc a₁ b₁}

private lemma measurableSet_openRect (a₀ b₀ a₁ b₁ : ℝ) : MeasurableSet (openRect a₀ b₀ a₁ b₁) := by
  have heq : openRect a₀ b₀ a₁ b₁ =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' (univ.pi fun i ↦ Ioo (![a₀, a₁] i) (![b₀, b₁] i)) := by
    ext p; simp [openRect, Fin.forall_fin_two]
  rw [heq]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).preimage
    (EuclideanSpace.equiv (Fin 2) ℝ).continuous.measurable

private lemma volume_openRect {a₀ b₀ : ℝ} (h₀ : a₀ ≤ b₀) (a₁ b₁ : ℝ) :
    volume (openRect a₀ b₀ a₁ b₁) = ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁)) := by
  have heq : openRect a₀ b₀ a₁ b₁ =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' (univ.pi fun i ↦ Ioo (![a₀, a₁] i) (![b₀, b₁] i)) := by
    ext p; simp [openRect, Fin.forall_fin_two]
  rw [heq, (PiLp.volume_preserving_ofLp (ι := Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    Real.volume_pi_Ioo, Fin.prod_univ_two]
  simp [← ENNReal.ofReal_mul (sub_nonneg.mpr h₀)]

private lemma volume_openRect_ne_top {a₀ b₀ : ℝ} (h₀ : a₀ ≤ b₀) (a₁ b₁ : ℝ) :
    volume (openRect a₀ b₀ a₁ b₁) ≠ ⊤ := by rw [volume_openRect h₀]; exact ENNReal.ofReal_ne_top

private lemma volume_real_openRect {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    volume.real (openRect a₀ b₀ a₁ b₁) = (b₀ - a₀) * (b₁ - a₁) := by
  rw [Measure.real, volume_openRect h₀,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁))]

private lemma volume_closedRect {a₀ b₀ : ℝ} (h₀ : a₀ ≤ b₀) (a₁ b₁ : ℝ) :
    volume (closedRect a₀ b₀ a₁ b₁) = ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁)) := by
  have heq : closedRect a₀ b₀ a₁ b₁ = (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Icc ![a₀, a₁] ![b₀, b₁] := by
    ext p; rw [mem_preimage, Set.mem_Icc, Pi.le_def, Pi.le_def, Fin.forall_fin_two,
      Fin.forall_fin_two]; dsimp [closedRect, Icc]; tauto
  rw [heq, (PiLp.volume_preserving_ofLp (ι := Fin 2)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi, Fin.prod_univ_two]
  simp [← ENNReal.ofReal_mul (sub_nonneg.mpr h₀)]

private lemma volume_closedRect_ne_top {a₀ b₀ : ℝ} (h₀ : a₀ ≤ b₀) (a₁ b₁ : ℝ) :
    volume (closedRect a₀ b₀ a₁ b₁) ≠ ⊤ := by rw [volume_closedRect h₀]; exact ENNReal.ofReal_ne_top

private lemma volume_real_closedRect {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    volume.real (closedRect a₀ b₀ a₁ b₁) = (b₀ - a₀) * (b₁ - a₁) := by
  rw [Measure.real, volume_closedRect h₀,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁))]

private lemma dyadicSplitCoord_evenGridNode (m i₀ k : ℕ) :
    dyadicSplitCoord (evenGridNode m i₀ k) = 0 := by
  set u := evenGridNode m i₀ k
  have hlen : u.length = 2 * m := length_evenGridNode m i₀ k
  have hw_f := dyadicUpper_sub_dyadicLower_one (false :: u)
  have hw_u := dyadicUpper_sub_dyadicLower_one u
  rw [List.length_cons, hlen, show (2 * m + 1) / 2 = m by omega, dyadicLower_false_cons] at hw_f
  rw [hlen, show (2 * m) / 2 = m by omega] at hw_u
  have hu_eq : dyadicUpper (false :: u) 1 = dyadicUpper u 1 := by linarith
  have hne1 : dyadicSplitCoord u ≠ 1 := fun h1 ↦ by
    rw [dyadicUpper_false_cons, h1] at hu_eq; simp only [↓reduceIte] at hu_eq
    linarith [dyadicLower_lt_dyadicUpper u 1]
  rcases Fin.exists_fin_two.mp ⟨dyadicSplitCoord u, rfl⟩ with h0 | h1
  · exact h0
  · exact (hne1 h1).elim

private lemma openRect_subset_false_evenGridNode {m i₀ k : ℕ} (hi₀ : i₀ < 2 ^ m) (hk : k < 2 ^ m) :
    openRect ((i₀ : ℝ) / (2 : ℝ) ^ m) (((i₀ : ℝ) + 1 / 2) / (2 : ℝ) ^ m)
      ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m) ⊆
        isotropicDyadicTree.cellRegion (false :: evenGridNode m i₀ k) := by
  set u := evenGridNode m i₀ k
  have hu : u ∈ levelNodes (2 * m) := evenGridNode_mem_levelNodes m i₀ k
  have hsc : dyadicSplitCoord u = 0 := dyadicSplitCoord_evenGridNode m i₀ k
  rcases dyadicGridCoord_even hu 0 with ⟨hl₀, hu₀⟩
  rcases dyadicGridCoord_even hu 1 with ⟨hl₁, hu₁⟩
  rw [dyadicGridCoord_evenGridNode_zero m hi₀ k] at hl₀ hu₀
  rw [dyadicGridCoord_evenGridNode_one m i₀ hk] at hl₁ hu₁
  intro p hp
  refine Ioo_subset_isotropicDyadicTree_cellRegion (false :: u) (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [dyadicLower_false_cons, dyadicUpper_false_cons, hsc, ↓reduceIte, hl₀, hu₀]
    rw [show ((i₀ : ℝ) / (2 : ℝ) ^ m + ((i₀ : ℝ) + 1) / (2 : ℝ) ^ m) / 2 =
      ((i₀ : ℝ) + 1 / 2) / (2 : ℝ) ^ m by ring]
    exact hp.1
  · simpa only [dyadicLower_false_cons, dyadicUpper_false_cons, hsc, one_ne_zero, ↓reduceIte,
      hl₁, hu₁] using hp.2

private lemma true_evenGridNode_subset_closedRect {m i₀ k : ℕ} (hi₀ : i₀ < 2 ^ m) (hk : k < 2 ^ m) :
    isotropicDyadicTree.cellRegion (true :: evenGridNode m i₀ k) ⊆
      closedRect (((i₀ : ℝ) + 1 / 2) / (2 : ℝ) ^ m) (((i₀ : ℝ) + 1) / (2 : ℝ) ^ m)
        ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m) := by
  set u := evenGridNode m i₀ k
  have hu : u ∈ levelNodes (2 * m) := evenGridNode_mem_levelNodes m i₀ k
  have hsc : dyadicSplitCoord u = 0 := dyadicSplitCoord_evenGridNode m i₀ k
  rcases dyadicGridCoord_even hu 0 with ⟨hl₀, hu₀⟩
  rcases dyadicGridCoord_even hu 1 with ⟨hl₁, hu₁⟩
  rw [dyadicGridCoord_evenGridNode_zero m hi₀ k] at hl₀ hu₀
  rw [dyadicGridCoord_evenGridNode_one m i₀ hk] at hl₁ hu₁
  intro p hp
  have h₀ := isotropicDyadicTree_cellRegion_subset_Icc (true :: u) hp 0
  have h₁ := isotropicDyadicTree_cellRegion_subset_Icc (true :: u) hp 1
  simp only [dyadicLower_true_cons, dyadicUpper_true_cons, hsc, ↓reduceIte, hl₀, hu₀] at h₀
  simp only [dyadicLower_true_cons, dyadicUpper_true_cons, hsc, one_ne_zero, ↓reduceIte,
    hl₁, hu₁] at h₁
  rw [show ((i₀ : ℝ) / (2 : ℝ) ^ m + ((i₀ : ℝ) + 1) / (2 : ℝ) ^ m) / 2 =
    ((i₀ : ℝ) + 1 / 2) / (2 : ℝ) ^ m by ring] at h₀
  exact ⟨h₀, h₁⟩

private lemma disjoint_cellRegion_of_ne_same_len {u v : List Bool}
    (hlen : u.length = v.length) (hne : u ≠ v) :
    Disjoint (isotropicDyadicTree.cellRegion u) (isotropicDyadicTree.cellRegion v) := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons b₁ u' ih =>
    cases v with
    | nil => simp at hlen
    | cons b₂ v' =>
      by_cases huv : u' = v'
      · subst huv
        have hb : b₁ ≠ b₂ := fun h ↦ hne (congrArg (· :: u') h)
        have hlr : Disjoint (isotropicDyadicTree.split u').leftHalfSpace
            (isotropicDyadicTree.split u').rightHalfSpace :=
          disjoint_left.mpr fun _ h1 h2 ↦
            not_lt_of_ge ((isotropicDyadicTree.split u').mem_leftHalfSpace.mp h1)
              ((isotropicDyadicTree.split u').mem_rightHalfSpace.mp h2)
        rcases b₁ with _ | _ <;> rcases b₂ with _ | _ <;> try exact (hb rfl).elim
        · rw [BinaryPartitionTree.cellRegion_false_cons, BinaryPartitionTree.cellRegion_true_cons]
          exact hlr.mono inter_subset_right inter_subset_right
        · rw [BinaryPartitionTree.cellRegion_true_cons, BinaryPartitionTree.cellRegion_false_cons]
          exact hlr.symm.mono inter_subset_right inter_subset_right
      · have hsub (b : Bool) (w : List Bool) :
            isotropicDyadicTree.cellRegion (b :: w) ⊆ isotropicDyadicTree.cellRegion w := by
          cases b <;> simp only [BinaryPartitionTree.cellRegion_false_cons,
            BinaryPartitionTree.cellRegion_true_cons] <;> exact inter_subset_left
        exact (ih (Nat.succ.inj hlen) huv).mono (hsub b₁ u') (hsub b₂ v')

private lemma volume_cellRegion_inter_ne_top (v : List Bool) :
    volume (isotropicDyadicTree.cellRegion v ∩ benchmarkDisk) ≠ ⊤ := by
  refine ((measure_mono inter_subset_left).trans_lt ?_).ne
  rw [volume_isotropicDyadicTree_cellRegion]; exact ENNReal.ofReal_lt_top

private lemma cellMean_benchmarkDiskIndicator (v : List Bool) :
    cellMean benchmarkDiskIndicator (isotropicDyadicTree.cellRegion v) =
      volume.real (isotropicDyadicTree.cellRegion v ∩ benchmarkDisk) /
        volume.real (isotropicDyadicTree.cellRegion v) := by
  rw [cellMean_def, setAverage_eq, smul_eq_mul, benchmarkDiskIndicator_def,
    setIntegral_indicator measurableSet_benchmarkDisk, setIntegral_const, smul_eq_mul, mul_one,
    inter_comm, div_eq_inv_mul]

private lemma waveletL2Norm_false_even_ge {m : ℕ} {u : List Bool} (hu : u ∈ levelNodes (2 * m)) :
    ((volume.real (isotropicDyadicTree.cellRegion (false :: u) ∩ benchmarkDisk) -
        volume.real (isotropicDyadicTree.cellRegion (true :: u) ∩ benchmarkDisk)) /
          (1 / (2 : ℝ) ^ m) ^ 2) * ((1 / (2 : ℝ) ^ m) / Real.sqrt 2) ≤
      waveletL2Norm benchmarkDiskIndicator isotropicDyadicTree (false :: u) := by
  set h : ℝ := 1 / (2 : ℝ) ^ m
  have hh_pos : 0 < h := by positivity
  have hlen : u.length = 2 * m := mem_levelNodes.mp hu
  have hvol_u : volume.real (isotropicDyadicTree.cellRegion u) = h ^ 2 := by
    rw [volume_real_isotropicDyadicTree_cellRegion, hlen, mul_comm 2 m, pow_mul]
    dsimp [h]; rw [one_div, inv_pow]; ring
  have hvol_f : volume.real (isotropicDyadicTree.cellRegion (false :: u)) = h ^ 2 / 2 := by
    rw [volume_real_isotropicDyadicTree_cellRegion, List.length_cons, hlen, pow_succ,
      mul_comm 2 m, pow_mul]; dsimp [h]; rw [one_div, inv_pow]; ring
  have hdisj : Disjoint (isotropicDyadicTree.cellRegion (false :: u) ∩ benchmarkDisk)
      (isotropicDyadicTree.cellRegion (true :: u) ∩ benchmarkDisk) :=
    (disjoint_cellRegion_of_ne_same_len (by simp) (by simp)).mono inter_subset_left
      inter_subset_left
  have hunion : isotropicDyadicTree.cellRegion u ∩ benchmarkDisk =
      (isotropicDyadicTree.cellRegion (false :: u) ∩ benchmarkDisk) ∪
        (isotropicDyadicTree.cellRegion (true :: u) ∩ benchmarkDisk) := by
    ext x; simp only [BinaryPartitionTree.cellRegion_false_cons,
      BinaryPartitionTree.cellRegion_true_cons, mem_union, mem_inter_iff,
      HyperplaneSplit.mem_leftHalfSpace, HyperplaneSplit.mem_rightHalfSpace]
    exact ⟨fun ⟨hx, hd⟩ ↦ (le_or_gt _ _).imp (fun hl ↦ ⟨⟨hx, hl⟩, hd⟩) (fun hr ↦ ⟨⟨hx, hr⟩, hd⟩),
      fun h ↦ h.elim (fun ⟨⟨hx, _⟩, hd⟩ ↦ ⟨hx, hd⟩) (fun ⟨⟨hx, _⟩, hd⟩ ↦ ⟨hx, hd⟩)⟩
  have hvol_sum : volume.real (isotropicDyadicTree.cellRegion u ∩ benchmarkDisk) =
      volume.real (isotropicDyadicTree.cellRegion (false :: u) ∩ benchmarkDisk) +
        volume.real (isotropicDyadicTree.cellRegion (true :: u) ∩ benchmarkDisk) := by
    rw [hunion, measureReal_union hdisj
      ((measurableSet_isotropicDyadicTree_cellRegion _).inter measurableSet_benchmarkDisk)
      (volume_cellRegion_inter_ne_top _) (volume_cellRegion_inter_ne_top _)]
  rw [waveletL2Norm_cons, cellMean_benchmarkDiskIndicator, cellMean_benchmarkDiskIndicator,
    hvol_f, hvol_u, hvol_sum, Real.sqrt_div (sq_nonneg h), Real.sqrt_sq hh_pos.le, Real.norm_eq_abs]
  have hdiff : volume.real (isotropicDyadicTree.cellRegion (false :: u) ∩ benchmarkDisk) /
        (h ^ 2 / 2) -
      (volume.real (isotropicDyadicTree.cellRegion (false :: u) ∩ benchmarkDisk) +
        volume.real (isotropicDyadicTree.cellRegion (true :: u) ∩ benchmarkDisk)) / h ^ 2 =
      (volume.real (isotropicDyadicTree.cellRegion (false :: u) ∩ benchmarkDisk) -
        volume.real (isotropicDyadicTree.cellRegion (true :: u) ∩ benchmarkDisk)) / h ^ 2 := by
    field_simp [hh_pos.ne']; ring
  rw [hdiff]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

/-! ### 4. Dyadic Column Lower Bound and Divergence for `0 < τ ≤ 1` -/

private lemma openRect_split_subset_left {m i₀ j : ℕ} {a b : ℝ}
    (hi₀ : i₀ < 2 ^ m) (hj1 : 1 ≤ j) (hj : j < 2 ^ m)
    (hy₀_half : 1 / 2 ≤ ((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
    (hy₀_le : ((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ upperArc b)
    (hy₂_ge : upperArc b ≤ ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
    (ha_lo : (i₀ : ℝ) / (2 : ℝ) ^ m ≤ a) (hab : a ≤ b)
    (hb_hi : b ≤ ((i₀ : ℝ) + 1 / 2) / (2 : ℝ) ^ m)
    (ha_arc : 17 / 32 ≤ a) (hb_arc : b ≤ 18 / 32) :
    (b - a) * (upperArc b - ((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) ≤
        volume.real (openRect a b (((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
          (min (upperArc b) ((j : ℝ) / (2 : ℝ) ^ m))) +
        volume.real (openRect a b ((j : ℝ) / (2 : ℝ) ^ m)
          (max (upperArc b) ((j : ℝ) / (2 : ℝ) ^ m))) ∧
      openRect a b (((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
          (min (upperArc b) ((j : ℝ) / (2 : ℝ) ^ m)) ⊆
        isotropicDyadicTree.cellRegion (false :: evenGridNode m i₀ (j - 1)) ∩ benchmarkDisk ∧
      openRect a b ((j : ℝ) / (2 : ℝ) ^ m) (max (upperArc b) ((j : ℝ) / (2 : ℝ) ^ m)) ⊆
        isotropicDyadicTree.cellRegion (false :: evenGridNode m i₀ j) ∩ benchmarkDisk := by
  set P : ℝ := (2 : ℝ) ^ m
  have hP : 0 < P := by positivity
  set y₀ : ℝ := ((j - 1 : ℕ) : ℝ) / P
  set y₁ : ℝ := (j : ℝ) / P
  set y₂ : ℝ := ((j + 1 : ℕ) : ℝ) / P
  have hj_sub : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj1
  have hy₀_y₁ : y₀ ≤ y₁ := div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1) hP.le
  have hy₀_min : y₀ ≤ min (upperArc b) y₁ := le_min hy₀_le hy₀_y₁
  have hy₁_max : y₁ ≤ max (upperArc b) y₁ := le_max_right _ _
  have hmax_y₂ : max (upperArc b) y₁ ≤ y₂ :=
    max_le hy₂_ge (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hP.le)
  refine ⟨?_, ?_, ?_⟩
  · rw [volume_real_openRect hab hy₀_min, volume_real_openRect hab hy₁_max, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [min_add_max (upperArc b) y₁])
      (sub_nonneg.mpr hab)
  · intro p hp
    refine ⟨openRect_subset_false_evenGridNode hi₀ (by omega)
      ⟨⟨ha_lo.trans_lt hp.1.1, hp.1.2.trans_le hb_hi⟩,
        ⟨hp.2.1, hj_sub ▸ hp.2.2.trans_le (min_le_right _ _)⟩⟩, ?_⟩
    have hp0 : p 0 ∈ Icc (17 / 32 : ℝ) (18 / 32) := ⟨ha_arc.trans hp.1.1.le, hp.1.2.le.trans hb_arc⟩
    rw [mem_benchmarkDisk_iff_le_upperArc hp0 (hy₀_half.trans hp.2.1.le)]
    exact (hp.2.2.le.trans (min_le_left _ _)).trans
      (upperArc_antitone hp0 ⟨ha_arc.trans hab, hb_arc⟩ hp.1.2.le)
  · intro p hp
    refine ⟨openRect_subset_false_evenGridNode hi₀ hj ?_, ?_⟩
    · refine ⟨⟨ha_lo.trans_lt hp.1.1, hp.1.2.trans_le hb_hi⟩, ⟨hp.2.1, ?_⟩⟩
      rw [show ((j : ℝ) + 1) / P = y₂ by dsimp [y₂]; push_cast; rfl]
      exact hp.2.2.trans_le hmax_y₂
    · have hp0 : p 0 ∈ Icc (17 / 32 : ℝ) (18 / 32) :=
        ⟨ha_arc.trans hp.1.1.le, hp.1.2.le.trans hb_arc⟩
      have hmax_eq : max (upperArc b) y₁ = upperArc b := max_eq_left <| by
        by_contra! hlt; have := hp.2.1.trans hp.2.2; rw [max_eq_right hlt.le] at this
        exact lt_irrefl _ this
      rw [mem_benchmarkDisk_iff_le_upperArc hp0 ((hy₀_half.trans hy₀_y₁).trans hp.2.1.le)]
      exact (hp.2.2.le.trans_eq hmax_eq).trans
        (upperArc_antitone hp0 ⟨ha_arc.trans hab, hb_arc⟩ hp.1.2.le)

private lemma exists_evenGridNode_waveletL2Norm_ge {m i₀ : ℕ} (hm : 6 ≤ m)
    (hi₀ : i₀ ∈ Finset.Ico (17 * 2 ^ (m - 5)) (18 * 2 ^ (m - 5))) :
    ∃ k < 2 ^ m, (1 / (128 * Real.sqrt 2)) * (1 / 2 : ℝ) ^ m ≤
      waveletL2Norm benchmarkDiskIndicator isotropicDyadicTree (false :: evenGridNode m i₀ k) := by
  set P : ℝ := (2 : ℝ) ^ m
  set h : ℝ := 1 / P
  have hP_pos : 0 < P := by positivity
  have hh_pos : 0 < h := by positivity
  have hP_ge : (64 : ℝ) ≤ P := by
    have : (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    norm_num at this; exact this
  have hpow_split : 2 ^ m = 32 * 2 ^ (m - 5) := by
    have hm5 : m = m - 5 + 5 := by omega
    calc 2 ^ m = 2 ^ (m - 5 + 5) := by rw [← hm5]
      _ = 32 * 2 ^ (m - 5) := by rw [pow_add]; ring
  have hP_split : P = 32 * (2 : ℝ) ^ (m - 5) := by dsimp [P]; exact_mod_cast hpow_split
  rw [Finset.mem_Ico] at hi₀
  have hi₀_lt : i₀ < 2 ^ m := by omega
  let xq : ℝ → ℝ := fun q ↦ ((i₀ : ℝ) + q) / P
  have hxq_le : ∀ {q₁ q₂ : ℝ}, q₁ ≤ q₂ → xq q₁ ≤ xq q₂ :=
    fun hq ↦ div_le_div_of_nonneg_right (by linarith) hP_pos.le
  have hxq_sub : ∀ q₁ q₂ : ℝ, xq q₂ - xq q₁ = (q₂ - q₁) * h := fun q₁ q₂ ↦ by dsimp [xq, h]; ring
  have hxq_lo : 17 / 32 ≤ xq 0 := by
    dsimp [xq]; rw [add_zero, le_div_iff₀ hP_pos]
    have h1 : (17 : ℝ) * (2 : ℝ) ^ (m - 5) ≤ (i₀ : ℝ) := by exact_mod_cast hi₀.1
    linarith [hP_split]
  have hxq_hi : xq 1 ≤ 18 / 32 := by
    dsimp [xq]; rw [div_le_iff₀ hP_pos]
    have h1 : (i₀ : ℝ) + 1 ≤ (18 : ℝ) * (2 : ℝ) ^ (m - 5) := by exact_mod_cast hi₀.2
    linarith [hP_split]
  have hxq_Icc : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → xq q ∈ Icc (17 / 32 : ℝ) (18 / 32) :=
    fun _ hq0 hq1 ↦ ⟨hxq_lo.trans (hxq_le hq0), (hxq_le hq1).trans hxq_hi⟩
  have hI0 := hxq_Icc 0 le_rfl zero_le_one
  have hI1 := hxq_Icc (1 / 4) (by norm_num) (by norm_num)
  have hI2 := hxq_Icc (1 / 2) (by norm_num) (by norm_num)
  have hI3 := hxq_Icc (3 / 4) (by norm_num) (by norm_num)
  have hI4 := hxq_Icc 1 zero_le_one le_rfl
  obtain ⟨hg₀_lo, hg₀_hi⟩ := upperArc_bounds hI0
  set j : ℕ := ⌊upperArc (xq 0) * P⌋₊
  have hj_ge44 : 44 ≤ j := Nat.le_floor (show (44 : ℝ) ≤ upperArc (xq 0) * P by nlinarith)
  have hj1 : 1 ≤ j := by omega
  have hj_le_arc : (j : ℝ) ≤ upperArc (xq 0) * P := Nat.floor_le (by positivity)
  have harc_lt_j1 : upperArc (xq 0) * P < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj_lt_pow : j < 2 ^ m := by
    have hlt : (j : ℝ) < ((2 ^ m : ℕ) : ℝ) := by simp only [Nat.cast_pow, Nat.cast_ofNat]; nlinarith
    exact_mod_cast hlt
  set y₀ : ℝ := ((j - 1 : ℕ) : ℝ) / P
  set y₁ : ℝ := (j : ℝ) / P
  set y₂ : ℝ := ((j + 1 : ℕ) : ℝ) / P
  have hj_sub_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hj1
  have hy₀_half : 1 / 2 ≤ y₀ := by rw [le_div_iff₀ hP_pos, hj_sub_cast]; nlinarith
  have hy₀_le_x₄ : y₀ ≤ upperArc (xq 1) := by
    have hdrop := (upperArc_chord_bounds hI0 hI4 (hxq_le zero_le_one)).2
    rw [hxq_sub, sub_zero, one_mul] at hdrop
    rw [div_le_iff₀ hP_pos, hj_sub_cast]
    have hmul := mul_le_mul_of_nonneg_right hdrop hP_pos.le
    rw [show 1 / 3 * h * P = 1 / 3 by dsimp [h]; field_simp [hP_pos.ne']] at hmul
    linarith
  have hy₂_ge_x₀ : upperArc (xq 0) ≤ y₂ := by
    dsimp [y₂]; rw [le_div_iff₀ hP_pos]
    have : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    linarith
  have hx0_eq : (i₀ : ℝ) / P = xq 0 := by dsimp [xq]; rw [add_zero]
  obtain ⟨hQ1_vol, hQ1b_sub, hQ1t_sub⟩ := openRect_split_subset_left hi₀_lt hj1 hj_lt_pow hy₀_half
    (hy₀_le_x₄.trans (upperArc_antitone hI1 hI4 (hxq_le (by norm_num))))
    ((upperArc_antitone hI0 hI1 (hxq_le (by norm_num))).trans hy₂_ge_x₀)
    hx0_eq.le (hxq_le (by norm_num)) (hxq_le (by norm_num)) hxq_lo hI1.2
  obtain ⟨hQ2_vol, hQ2b_sub, hQ2t_sub⟩ := openRect_split_subset_left hi₀_lt hj1 hj_lt_pow hy₀_half
    (hy₀_le_x₄.trans (upperArc_antitone hI2 hI4 (hxq_le (by norm_num))))
    ((upperArc_antitone hI0 hI2 (hxq_le (by norm_num))).trans hy₂_ge_x₀)
    (hx0_eq.le.trans (hxq_le (by norm_num))) (hxq_le (by norm_num)) le_rfl hI1.1 hI2.2
  set u_bot := evenGridNode m i₀ (j - 1)
  set u_top := evenGridNode m i₀ j
  have hdisj_q : ∀ a₁ b₁ c₁ d₁ : ℝ,
      Disjoint (openRect (xq 0) (xq (1 / 4)) a₁ b₁) (openRect (xq (1 / 4)) (xq (1 / 2)) c₁ d₁) :=
    fun _ _ _ _ ↦ disjoint_left.mpr fun _ hp1 hp2 ↦ (hp1.1.2.trans hp2.1.1).false
  have hleft_bot : volume.real (openRect (xq 0) (xq (1 / 4)) y₀ (min (upperArc (xq (1 / 4))) y₁)) +
      volume.real (openRect (xq (1 / 4)) (xq (1 / 2)) y₀ (min (upperArc (xq (1 / 2))) y₁)) ≤
        volume.real (isotropicDyadicTree.cellRegion (false :: u_bot) ∩ benchmarkDisk) := by
    rw [← measureReal_union (hdisj_q _ _ _ _) (measurableSet_openRect _ _ _ _)
      (volume_openRect_ne_top (hxq_le (by norm_num)) _ _)
      (volume_openRect_ne_top (hxq_le (by norm_num)) _ _)]
    exact measureReal_mono (union_subset hQ1b_sub hQ2b_sub) (volume_cellRegion_inter_ne_top _)
  have hleft_top : volume.real (openRect (xq 0) (xq (1 / 4)) y₁ (max (upperArc (xq (1 / 4))) y₁)) +
      volume.real (openRect (xq (1 / 4)) (xq (1 / 2)) y₁ (max (upperArc (xq (1 / 2))) y₁)) ≤
        volume.real (isotropicDyadicTree.cellRegion (false :: u_top) ∩ benchmarkDisk) := by
    rw [← measureReal_union (hdisj_q _ _ _ _) (measurableSet_openRect _ _ _ _)
      (volume_openRect_ne_top (hxq_le (by norm_num)) _ _)
      (volume_openRect_ne_top (hxq_le (by norm_num)) _ _)]
    exact measureReal_mono (union_subset hQ1t_sub hQ2t_sub) (volume_cellRegion_inter_ne_top _)
  have hleft_sum : (h / 4) * (upperArc (xq (1 / 4)) - y₀) +
      (h / 4) * (upperArc (xq (1 / 2)) - y₀) ≤
        volume.real (isotropicDyadicTree.cellRegion (false :: u_bot) ∩ benchmarkDisk) +
          volume.real (isotropicDyadicTree.cellRegion (false :: u_top) ∩ benchmarkDisk) := by
    rw [hxq_sub, show (1 / 4 - 0) * h = h / 4 by ring] at hQ1_vol
    rw [hxq_sub, show (1 / 2 - 1 / 4) * h = h / 4 by ring] at hQ2_vol
    linarith [hQ1_vol, hQ2_vol, hleft_bot, hleft_top]
  have hubot_ne_utop : u_bot ≠ u_top := fun heq ↦ by
    have h1 := congrArg (fun w ↦ dyadicGridCoord w 1) heq
    dsimp [u_bot, u_top] at h1
    rw [dyadicGridCoord_evenGridNode_one m i₀ (by omega : j - 1 < 2 ^ m),
      dyadicGridCoord_evenGridNode_one m i₀ hj_lt_pow] at h1
    omega
  have hright_disj : Disjoint (isotropicDyadicTree.cellRegion (true :: u_bot) ∩ benchmarkDisk)
      (isotropicDyadicTree.cellRegion (true :: u_top) ∩ benchmarkDisk) :=
    (disjoint_cellRegion_of_ne_same_len (by simp [u_bot, u_top])
      (fun hc ↦ hubot_ne_utop (List.cons.inj hc).2)).mono inter_subset_left inter_subset_left
  have hright_sub : (isotropicDyadicTree.cellRegion (true :: u_bot) ∩ benchmarkDisk) ∪
      (isotropicDyadicTree.cellRegion (true :: u_top) ∩ benchmarkDisk) ⊆
        closedRect (xq (1 / 2)) (xq (3 / 4)) y₀ (upperArc (xq (1 / 2))) ∪
          closedRect (xq (3 / 4)) (xq 1) y₀ (upperArc (xq (3 / 4))) := by
    intro p hp
    have hp_box : p 0 ∈ Icc (xq (1 / 2)) (xq 1) ∧ y₀ ≤ p 1 ∧ p ∈ benchmarkDisk := by
      rcases hp with ⟨hp_c, hp_d⟩ | ⟨hp_c, hp_d⟩
      · have hb := true_evenGridNode_subset_closedRect hi₀_lt (by omega : j - 1 < 2 ^ m) hp_c
        exact ⟨hb.1, hb.2.1, hp_d⟩
      · have ht := true_evenGridNode_subset_closedRect hi₀_lt hj_lt_pow hp_c
        have hy01 : y₀ ≤ y₁ := div_le_div_of_nonneg_right (by rw [hj_sub_cast]; linarith) hP_pos.le
        exact ⟨ht.1, hy01.trans ht.2.1, hp_d⟩
    have hp0_Icc : p 0 ∈ Icc (17 / 32 : ℝ) (18 / 32) :=
      ⟨hI2.1.trans hp_box.1.1, hp_box.1.2.trans hxq_hi⟩
    have hp1_arc := (mem_benchmarkDisk_iff_le_upperArc hp0_Icc (hy₀_half.trans hp_box.2.1)).mp
      hp_box.2.2
    rcases le_total (p 0) (xq (3 / 4)) with hp03 | hp30
    · exact Or.inl ⟨⟨hp_box.1.1, hp03⟩,
        ⟨hp_box.2.1, hp1_arc.trans (upperArc_antitone hI2 hp0_Icc hp_box.1.1)⟩⟩
    · exact Or.inr ⟨⟨hp30, hp_box.1.2⟩,
        ⟨hp_box.2.1, hp1_arc.trans (upperArc_antitone hI3 hp0_Icc hp30)⟩⟩
  have h23 : xq (1 / 2) ≤ xq (3 / 4) := hxq_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
  have h34 : xq (3 / 4) ≤ xq 1 := hxq_le (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hright_sum :
      volume.real (isotropicDyadicTree.cellRegion (true :: u_bot) ∩ benchmarkDisk) +
        volume.real (isotropicDyadicTree.cellRegion (true :: u_top) ∩ benchmarkDisk) ≤
          (h / 4) * (upperArc (xq (1 / 2)) - y₀) + (h / 4) * (upperArc (xq (3 / 4)) - y₀) := by
    have hunion_fin : volume (closedRect (xq (1 / 2)) (xq (3 / 4)) y₀ (upperArc (xq (1 / 2))) ∪
        closedRect (xq (3 / 4)) (xq 1) y₀ (upperArc (xq (3 / 4)))) ≠ ⊤ :=
      ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
        ⟨(volume_closedRect_ne_top h23 _ _).lt_top,
          (volume_closedRect_ne_top h34 _ _).lt_top⟩)).ne
    rw [← measureReal_union hright_disj
      ((measurableSet_isotropicDyadicTree_cellRegion _).inter measurableSet_benchmarkDisk)
      (volume_cellRegion_inter_ne_top _) (volume_cellRegion_inter_ne_top _)]
    refine (measureReal_mono hright_sub hunion_fin).trans ((measureReal_union_le _ _).trans_eq ?_)
    rw [volume_real_closedRect h23
        (hy₀_le_x₄.trans (upperArc_antitone hI2 hI4 (hxq_le (by norm_num : (1 / 2 : ℝ) ≤ 1)))),
      volume_real_closedRect h34 (hy₀_le_x₄.trans (upperArc_antitone hI3 hI4 h34)),
      hxq_sub, hxq_sub]
    ring
  have hchord13 : h / 16 ≤ upperArc (xq (1 / 4)) - upperArc (xq (3 / 4)) := by
    have hc := (upperArc_chord_bounds hI1 hI3 (hxq_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4))).1
    rw [hxq_sub] at hc; linarith
  have hdelta_sum : h ^ 2 / 64 ≤
      (volume.real (isotropicDyadicTree.cellRegion (false :: u_bot) ∩ benchmarkDisk) -
        volume.real (isotropicDyadicTree.cellRegion (true :: u_bot) ∩ benchmarkDisk)) +
      (volume.real (isotropicDyadicTree.cellRegion (false :: u_top) ∩ benchmarkDisk) -
        volume.real (isotropicDyadicTree.cellRegion (true :: u_top) ∩ benchmarkDisk)) := by
    nlinarith [hleft_sum, hright_sum, hchord13]
  have hadd := add_le_add
    (waveletL2Norm_false_even_ge (evenGridNode_mem_levelNodes m i₀ (j - 1)))
    (waveletL2Norm_false_even_ge (evenGridNode_mem_levelNodes m i₀ j))
  change (_ / h ^ 2) * (h / Real.sqrt 2) + (_ / h ^ 2) * (h / Real.sqrt 2) ≤ _ at hadd
  rw [← add_mul, ← add_div] at hadd
  have hw_sum : h / (64 * Real.sqrt 2) ≤
      waveletL2Norm benchmarkDiskIndicator isotropicDyadicTree (false :: u_bot) +
        waveletL2Norm benchmarkDiskIndicator isotropicDyadicTree (false :: u_top) := by
    have hdiv := (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hdelta_sum (sq_nonneg h)) (by positivity)).trans hadd
    rwa [show (h ^ 2 / 64 / h ^ 2) * (h / Real.sqrt 2) = h / (64 * Real.sqrt 2) by
      field_simp [hh_pos.ne']] at hdiv
  rw [show (1 / 2 : ℝ) ^ m = h by simp [h, P, one_div, inv_pow]]
  by_cases hcmp : (1 / (128 * Real.sqrt 2)) * h ≤
      waveletL2Norm benchmarkDiskIndicator isotropicDyadicTree (false :: u_bot)
  · exact ⟨j - 1, by omega, hcmp⟩
  · refine ⟨j, hj_lt_pow, ?_⟩
    have h2 : h / (64 * Real.sqrt 2) = 2 * ((1 / (128 * Real.sqrt 2)) * h) := by ring
    dsimp only [u_top] at hw_sum
    linarith

private lemma level_waveletL2Norm_sum_ge {m : ℕ} (hm : 6 ≤ m) :
    ENNReal.ofReal (1 / (4096 * Real.sqrt 2)) ≤
      ∑ w ∈ levelNodes (2 * m + 1),
        ENNReal.ofReal (waveletL2Norm benchmarkDiskIndicator isotropicDyadicTree w) := by
  classical
  set I : Finset ℕ := Finset.Ico (17 * 2 ^ (m - 5)) (18 * 2 ^ (m - 5))
  have hpow_split : 2 ^ m = 32 * 2 ^ (m - 5) := by
    have hm5 : m = m - 5 + 5 := by omega
    calc 2 ^ m = 2 ^ (m - 5 + 5) := by rw [← hm5]
      _ = 32 * 2 ^ (m - 5) := by rw [pow_add]; ring
  let kSel : ℕ → ℕ := fun i₀ ↦
    if h : i₀ ∈ I then (exists_evenGridNode_waveletL2Norm_ge hm h).choose else 0
  let wSel : ℕ → List Bool := fun i₀ ↦ false :: evenGridNode m i₀ (kSel i₀)
  have hw_inj : (I : Set ℕ).InjOn wSel := fun i₀ hi₀ i₀' hi₀' heq ↦ by
    have hc := congrArg (fun u ↦ dyadicGridCoord u 0) (List.cons.inj heq).2
    have hi₀_lt : i₀ < 2 ^ m := by have := Finset.mem_Ico.mp hi₀; omega
    have hi₀'_lt : i₀' < 2 ^ m := by have := Finset.mem_Ico.mp hi₀'; omega
    rwa [dyadicGridCoord_evenGridNode_zero m hi₀_lt _,
      dyadicGridCoord_evenGridNode_zero m hi₀'_lt _] at hc
  have hsub : I.image wSel ⊆ levelNodes (2 * m + 1) := fun w hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨i₀, _, rfl⟩; rw [mem_levelNodes]; simp [wSel]
  have hcard : I.card = 2 ^ (m - 5) := by dsimp [I]; rw [Nat.card_Ico]; omega
  let term : List Bool → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal (waveletL2Norm benchmarkDiskIndicator isotropicDyadicTree w)
  calc ENNReal.ofReal (1 / (4096 * Real.sqrt 2))
      = ENNReal.ofReal ((I.card : ℝ) * ((1 / (128 * Real.sqrt 2)) * (1 / 2 : ℝ) ^ m)) := by
        congr 1
        have hpow_real : (2 : ℝ) ^ m = 32 * (2 : ℝ) ^ (m - 5) := by exact_mod_cast hpow_split
        rw [hcard, Nat.cast_pow, Nat.cast_ofNat, one_div (2 : ℝ), inv_pow, hpow_real]
        have hne : (2 : ℝ) ^ (m - 5) ≠ 0 := by positivity
        field_simp [hne]; ring
    _ = ∑ _i₀ ∈ I, ENNReal.ofReal ((1 / (128 * Real.sqrt 2)) * (1 / 2 : ℝ) ^ m) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Finset.sum_const,
          nsmul_eq_mul]
    _ ≤ ∑ i₀ ∈ I, term (wSel i₀) := Finset.sum_le_sum fun i₀ hi₀ ↦ ENNReal.ofReal_le_ofReal <| by
        simpa [wSel, kSel, hi₀] using (exists_evenGridNode_waveletL2Norm_ge hm hi₀).choose_spec.2
    _ = ∑ w ∈ I.image wSel, term w := (Finset.sum_image (f := term) hw_inj).symm
    _ ≤ ∑ w ∈ levelNodes (2 * m + 1), term w := Finset.sum_le_sum_of_subset hsub

/-- At the critical exponent `τ = 1`, the indicator of `benchmarkDisk` has infinite
`1`-sparsity on the non-adaptive isotropic dyadic tree `isotropicDyadicTree`. -/
theorem tauSparsity_benchmarkDisk_one_eq_top :
    treeTauSparsity benchmarkDiskIndicator isotropicDyadicTree 1 = ⊤ := by
  classical
  rw [treeTauSparsity_def]; simp only [div_one, ENNReal.rpow_one]
  let term : List Bool → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal (waveletL2Norm benchmarkDiskIndicator isotropicDyadicTree w)
  set c : ℝ := 1 / (4096 * Real.sqrt 2)
  have hc_pos : 0 < c := by positivity
  by_contra hne_top
  have hlt_top : (∑' u : {u : List Bool // u ≠ []}, term u.1) < ⊤ := lt_top_iff_ne_top.mpr hne_top
  set M : ℝ := (∑' u : {u : List Bool // u ≠ []}, term u.1).toReal
  let N : ℕ := ⌈M / c⌉₊ + 1
  let S : Finset (List Bool) := (Finset.Ico 6 (6 + N)).biUnion fun m ↦ levelNodes (2 * m + 1)
  have hdisj : ((Finset.Ico 6 (6 + N) : Set ℕ)).PairwiseDisjoint
      (fun m ↦ levelNodes (2 * m + 1)) := fun m₁ _ m₂ _ hne ↦
    Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦ hne <| by
      have h1 := mem_levelNodes.mp hw₁; have h2 := mem_levelNodes.mp hw₂; omega
  have hw_ne : ∀ w ∈ S, w ≠ [] := fun w hw hnil ↦ by
    rcases Finset.mem_biUnion.mp hw with ⟨_, _, hwm⟩
    have hlen := mem_levelNodes.mp hwm; simp [hnil] at hlen
  let toNonRoot : {w : List Bool // w ∈ S} → {u : List Bool // u ≠ []} :=
    fun w ↦ ⟨w.1, hw_ne w.1 w.2⟩
  have h_inj : (S.attach : Set {w : List Bool // w ∈ S}).InjOn toNonRoot :=
    fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : {u : List Bool // u ≠ []} ↦ x.1) h)
  let T : Finset {u : List Bool // u ≠ []} := S.attach.image toNonRoot
  have hsum_ge : ENNReal.ofReal ((N : ℝ) * c) ≤ ∑' u : {u : List Bool // u ≠ []}, term u.1 := by
    calc ENNReal.ofReal ((N : ℝ) * c)
        = ∑ _m ∈ Finset.Ico 6 (6 + N), ENNReal.ofReal c := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Finset.sum_const,
            Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.Ico 6 (6 + N), ∑ w ∈ levelNodes (2 * m + 1), term w :=
          Finset.sum_le_sum fun m hm ↦ level_waveletL2Norm_sum_ge (Finset.mem_Ico.mp hm).1
      _ = ∑ w ∈ S, term w := (Finset.sum_biUnion hdisj).symm
      _ = ∑ u ∈ T, term u.1 := by
          dsimp [T]; rw [Finset.sum_image (f := fun u : {u : List Bool // u ≠ []} ↦ term u.1) h_inj]
          exact (Finset.sum_attach S term).symm
      _ ≤ ∑' u : {u : List Bool // u ≠ []}, term u.1 := sum_le_tsum T
  have hreal_le : (N : ℝ) * c ≤ M := by
    have := ENNReal.toReal_mono hlt_top.ne hsum_ge
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hMc : M ≤ (⌈M / c⌉₊ : ℝ) * c := (div_le_iff₀ hc_pos).mp (Nat.le_ceil _)
  have hN : (N : ℝ) = (⌈M / c⌉₊ : ℝ) + 1 := by simp [N]
  nlinarith

/-! ### 5. Exact Threshold Equivalence, Critical Transition Index `τ* = 1`, and `α* = 1 / 2` -/

/-- For every `0 < τ ≤ 1`, the indicator of `benchmarkDisk` has infinite tree `τ`-sparsity on
`isotropicDyadicTree`. -/
theorem tauSparsity_benchmarkDisk_eq_top_of_le_one {τ : ℝ} (h0 : 0 < τ) (hle : τ ≤ 1) :
    treeTauSparsity benchmarkDiskIndicator isotropicDyadicTree τ = ⊤ :=
  top_unique <| tauSparsity_benchmarkDisk_one_eq_top ▸ treeTauSparsity_anti h0 hle

/-- For every `τ > 1`, the indicator of `benchmarkDisk` has finite tree `τ`-sparsity on
`isotropicDyadicTree`. -/
theorem tauSparsity_benchmarkDisk_lt_top_of_one_lt {τ : ℝ} (hτ : 1 < τ) :
    treeTauSparsity benchmarkDiskIndicator isotropicDyadicTree τ < ⊤ := by
  rw [benchmarkDiskIndicator_def]
  exact tauSparsity_smoothCompactDomain_lt_top_of_one_lt benchmarkDisk_subset_unitCube
    isCompactSmoothDomain_benchmarkDisk hτ

/-- Sharpness and threshold characterization on `benchmarkDisk`: for `0 < τ`, the tree
`τ`-sparsity on `isotropicDyadicTree` is finite if and only if `1 < τ`. -/
theorem tauSparsity_benchmarkDisk_lt_top_iff {τ : ℝ} (h0 : 0 < τ) :
    treeTauSparsity benchmarkDiskIndicator isotropicDyadicTree τ < ⊤ ↔ 1 < τ := by
  refine ⟨fun hlt ↦ by_contra fun hnot ↦ ?_, tauSparsity_benchmarkDisk_lt_top_of_one_lt⟩
  exact hlt.ne (tauSparsity_benchmarkDisk_eq_top_of_le_one h0 (not_lt.mp hnot))

/-- Single-tree forest `τ`-sparsity threshold characterization on `benchmarkDisk`: for `0 < τ`,
`forestTauSparsity` on `(fun _ : Fin 1 ↦ isotropicDyadicTree)` is finite if and only if `1 < τ`. -/
theorem forestTauSparsity_benchmarkDisk_lt_top_iff {τ : ℝ} (h0 : 0 < τ) :
    forestTauSparsity benchmarkDiskIndicator (fun _ : Fin 1 ↦ isotropicDyadicTree) τ < ⊤ ↔
      1 < τ := by
  rw [forestTauSparsity_singleton, tauSparsity_benchmarkDisk_lt_top_iff h0]

/-- Exact transition `τ`-index `τ* = 1` of `benchmarkDiskIndicator` on `isotropicDyadicTree`. -/
theorem transitionIndex_benchmarkDisk_isotropicDyadicTree :
    transitionIndex benchmarkDiskIndicator (fun _ : Fin 1 ↦ isotropicDyadicTree) = 1 :=
  transitionIndex_singleton_eq_of_cutoff ⟨by norm_num, by norm_num⟩
    (fun _ hτ ↦ tauSparsity_benchmarkDisk_eq_top_of_le_one hτ.1 hτ.2.le)
    (fun _ hτ ↦ tauSparsity_benchmarkDisk_lt_top_of_one_lt hτ.1)

/-- Exact critical `α`-score `α* = 1 / 2` of `benchmarkDiskIndicator` on `isotropicDyadicTree`. -/
theorem alphaScore_benchmarkDisk_isotropicDyadicTree :
    alphaScore (transitionIndex benchmarkDiskIndicator (fun _ : Fin 1 ↦ isotropicDyadicTree)) =
      1 / 2 := by
  rw [transitionIndex_benchmarkDisk_isotropicDyadicTree, alphaScore_def]; norm_num

private lemma hasSmoothBoundary_of_isSmoothBoundedDomain_two
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : TauCeti.PDE.IsSmoothBoundedDomain U) :
    EuclideanGeometry.HasSmoothBoundary ∞ U := by
  rcases TauCeti.PDE.isSmoothBoundedDomain_iff.mp hU with ⟨hopen, _, hcharts⟩
  refine EuclideanGeometry.hasSmoothBoundary_iff.mpr ⟨hopen, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨V, φ, hV, hxV, hφ, _, hgrad, hchart⟩ := hcharts x₀ hx₀
  refine EuclideanGeometry.hasSmoothBoundaryAt_iff.mpr
    ⟨hx₀, V, φ, EuclideanGeometry.isLocalDefiningFun_iff.mpr
      ⟨hV, hxV, hφ.contDiffOn, hgrad, fun x hx ↦ ?_⟩⟩
  have hmem := Set.ext_iff.mp hchart x
  exact ⟨fun hxU ↦ (hmem.mp ⟨hx, hxU⟩).2, fun hxφ ↦ (hmem.mpr ⟨hx, hxφ⟩).2⟩

/-- Joint non-vacuity witness inside `unitCube 2`: `benchmarkDisk` and the concentric circle of
radius `3 / 8` lie inside `unitCube 2`, are smoothly non-linearly separable yet fail linear
separability, while `isotropicDyadicTree` is axis-aligned and refining and yields the exact
`1 < τ` finiteness cutoff, interior transition index `τ* = 1 ∈ (0, 2)`, and positive critical
`α`-score `α* = 1 / 2 > 0`. -/
theorem benchmarkDisk_joint_nonvacuity :
    let outerCircle : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere benchmarkCenter (3 / 8)
    benchmarkDisk ⊆ unitCube 2 ∧ outerCircle ⊆ unitCube 2 ∧
      TauCeti.PDE.IsCompactSmoothDomain benchmarkDisk ∧
      AreNonlinearlySeparable ![benchmarkDisk, outerCircle] ∧
      ¬ AreLinearlySeparable benchmarkDisk outerCircle ∧
      isotropicDyadicTree.IsAxisAligned ∧ isotropicDyadicTree.IsRefining ∧
      (∀ τ : ℝ, 0 < τ →
        (treeTauSparsity benchmarkDiskIndicator isotropicDyadicTree τ < ⊤ ↔ 1 < τ)) ∧
      transitionIndex benchmarkDiskIndicator (fun _ : Fin 1 ↦ isotropicDyadicTree) = 1 ∧
      transitionIndex benchmarkDiskIndicator (fun _ : Fin 1 ↦ isotropicDyadicTree) ∈
        Ioo (0 : ℝ) 2 ∧
      alphaScore (transitionIndex benchmarkDiskIndicator (fun _ : Fin 1 ↦ isotropicDyadicTree)) =
        1 / 2 ∧
      0 < alphaScore
        (transitionIndex benchmarkDiskIndicator (fun _ : Fin 1 ↦ isotropicDyadicTree)) := by
  intro outerCircle
  have houter_sub : outerCircle ⊆ unitCube 2 := fun x hx ↦ by
    rw [Metric.mem_sphere, dist_eq_norm] at hx
    refine mem_unitCube.mpr fun i ↦ ?_
    have hi : |x i - 1 / 2| ≤ 3 / 8 := by
      simpa [benchmarkCenter_apply, Real.norm_eq_abs, hx] using
        PiLp.norm_apply_le (x - benchmarkCenter) i
    exact ⟨by linarith [(abs_le.mp hi).1], by linarith [(abs_le.mp hi).2]⟩
  have hnonlin : AreNonlinearlySeparable ![benchmarkDisk, outerCircle] := by
    rw [areNonlinearlySeparable_iff_pairwiseDisjoint]
    let M₀ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball benchmarkCenter (9 / 32)
    let M₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.ball benchmarkCenter (1 / 2) \ Metric.closedBall benchmarkCenter (11 / 32)
    have hd : Disjoint M₀ M₁ := disjoint_left.mpr fun _ hx₀ hx₁ ↦ hx₁.2 <| by
      rw [Metric.mem_ball] at hx₀; rw [Metric.mem_closedBall]; linarith
    refine ⟨![M₀, M₁], fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · simpa [M₀] using (EuclideanGeometry.hasSmoothBoundary_ball benchmarkCenter
          (by norm_num : (0 : ℝ) < 9 / 32)).of_le le_top
      · simpa [M₁] using hasSmoothBoundary_of_isSmoothBoundedDomain_two
          (TauCeti.PDE.isSmoothBoundedDomain_ball_diff_closedBall benchmarkCenter
            (by norm_num : (0 : ℝ) < 11 / 32) (by norm_num : (11 / 32 : ℝ) < 1 / 2))
    · fin_cases i <;> intro x hx
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, mem_benchmarkDisk] at hx
        simp only [Fin.zero_eta, Matrix.cons_val_zero, M₀, Metric.mem_ball]; linarith
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, outerCircle,
          Metric.mem_sphere] at hx
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, M₁, Set.mem_sdiff,
          Metric.mem_ball, Metric.mem_closedBall, hx, not_le]; norm_num
    · fin_cases i <;> fin_cases j <;>
        [exact absurd rfl hij; simpa using hd; simpa using hd.symm; exact absurd rfl hij]
  have hnotlin : ¬ AreLinearlySeparable benchmarkDisk outerCircle := fun hlin ↦
    not_areLinearlySeparable_concentricSpheres (by decide : 1 ≤ 2) benchmarkCenter
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 3 / 8)
      (hlin.mono Metric.sphere_subset_closedBall Subset.rfl)
  refine ⟨benchmarkDisk_subset_unitCube, houter_sub, isCompactSmoothDomain_benchmarkDisk,
    hnonlin, hnotlin, isotropicDyadicTree_isAxisAligned, isotropicDyadicTree_isRefining,
    fun _ h0 ↦ tauSparsity_benchmarkDisk_lt_top_iff h0,
    transitionIndex_benchmarkDisk_isotropicDyadicTree, ?_,
    alphaScore_benchmarkDisk_isotropicDyadicTree, ?_⟩
  · rw [transitionIndex_benchmarkDisk_isotropicDyadicTree]; norm_num
  · rw [alphaScore_benchmarkDisk_isotropicDyadicTree]; norm_num

end Papers.arxiv_2105_06849
