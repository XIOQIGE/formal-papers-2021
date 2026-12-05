module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Gharib, Fatemeh Afghah, "How UAVs'
   Highly Dynamic 3D Movement Improves Network Security?", arXiv:2105.02608,
   https://arxiv.org/abs/2105.02608. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.IdentDistrib

import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2D and 3D Communication Density and Communication-Ball Volumes

This module formalizes the communication density parameter defined in Section 3.2
(`main.tex:159-162`) of `arXiv:2105.02608`, proves its exact relation to Lebesgue volumes of
Euclidean communication disks (2D MANET/VANET) and communication spheres (3D FANET), proves its
probabilistic expectation identity under uniform node placement, and records a compiling
counterexample to the printed `3/4 * π * r³` sphere-volume typo at `main.tex:161`.

## Main definitions

* `Papers.arxiv_2105_02608.commArea2D`: 2D communication disk area `π r²`.
* `Papers.arxiv_2105_02608.commVolume3D`: 3D communication ball volume `(4 / 3) π r³`.
* `Papers.arxiv_2105_02608.commDensity2D`: 2D communication density `n / (X Y / (π r²))`
  (`main.tex:161`).
* `Papers.arxiv_2105_02608.commDensity3D`: 3D communication density
  `n / (X Y Z / ((4 / 3) π r³))` (`main.tex:161`, using the true ball volume `(4 / 3) π r³`).
* `Papers.arxiv_2105_02608.nodeCountInRegion`: random count of nodes inside a measurable region
  `B` at a time snapshot.

## Main results

* `Papers.arxiv_2105_02608.volume_commBall2D` and `volume_commBall3D`: exact Lebesgue volumes of
  Euclidean balls in `ℝ²` and `ℝ³`.
* `Papers.arxiv_2105_02608.volume_commBall3D_ne_three_fourths`: compiling refutation of the
  printed `(3 / 4) π r³` formula at `main.tex:161` for every `r > 0`.
* `Papers.arxiv_2105_02608.integral_nodeCountInRegion_uniform_2D` and
  `integral_nodeCountInRegion_uniform_3D`: expected number of uniformly placed nodes inside a
  communication ball equals `commDensity2D` (in 2D) and `commDensity3D` (in 3D).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Real ENNReal

namespace Papers.arxiv_2105_02608

/-- Area `π r²` of the 2D communication disk of radius `r` (`main.tex:161`). -/
@[expose]
noncomputable def commArea2D (r : ℝ) : ℝ :=
  π * r ^ 2

/-- Volume `(4 / 3) π r³` of the 3D Euclidean communication ball of radius `r` (correcting the
printed `(3 / 4) π r³` typo at `main.tex:161`). -/
@[expose]
noncomputable def commVolume3D (r : ℝ) : ℝ :=
  (4 / 3 : ℝ) * π * r ^ 3

/-- 2D communication density `n / (X Y / (π r²))` for `n` nodes in an `X × Y` area with
communication range `r` (`main.tex:161`). -/
@[expose]
noncomputable def commDensity2D (n : ℕ) (X Y r : ℝ) : ℝ :=
  (n : ℝ) / ((X * Y) / commArea2D r)

/-- 3D communication density `n / (X Y Z / ((4 / 3) π r³))` for `n` UAV nodes in an `X × Y × Z`
space with communication range `r` (`main.tex:161`, using the true 3D ball volume). -/
@[expose]
noncomputable def commDensity3D (n : ℕ) (X Y Z r : ℝ) : ℝ :=
  (n : ℝ) / ((X * Y * Z) / commVolume3D r)

/-- Number of nodes among `X 0, ..., X (n - 1)` located in a region `B` at a time snapshot. -/
@[expose]
noncomputable def nodeCountInRegion {α Ω : Type*} (X : ℕ → Ω → α) (n : ℕ) (B : Set α) (ω : Ω) :
    ℝ :=
  ∑ i ∈ Finset.range n, B.indicator (fun _ ↦ (1 : ℝ)) (X i ω)

/-- Positivity of the 2D communication disk area for positive communication range `r > 0`. -/
theorem commArea2D_pos {r : ℝ} (hr : 0 < r) : 0 < commArea2D r := by
  rw [commArea2D]; positivity

/-- Positivity of the 3D communication ball volume for positive communication range `r > 0`. -/
theorem commVolume3D_pos {r : ℝ} (hr : 0 < r) : 0 < commVolume3D r := by
  rw [commVolume3D]; positivity

/-- The node count in any region `B` is nonnegative. -/
theorem nodeCountInRegion_nonneg {α Ω : Type*} (X : ℕ → Ω → α) (n : ℕ) (B : Set α) (ω : Ω) :
    0 ≤ nodeCountInRegion X n B ω := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases h : X i ω ∈ B <;> simp [h]

/-- At most `n` of the `n` nodes can lie inside any region `B` at a time snapshot. -/
theorem nodeCountInRegion_le {α Ω : Type*} (X : ℕ → Ω → α) (n : ℕ) (B : Set α) (ω : Ω) :
    nodeCountInRegion X n B ω ≤ (n : ℝ) := by
  calc
    nodeCountInRegion X n B ω
      ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases h : X i ω ∈ B <;> simp [h]
    _ = (n : ℝ) := by simp

/-- Scaling the region node count by `V⁻¹` distributes across the per-node indicators. -/
theorem nodeCountInRegion_div_eq_sum {α Ω : Type*} (X : ℕ → Ω → α) (n : ℕ) (B : Set α) (V : ℝ)
    (ω : Ω) :
    nodeCountInRegion X n B ω / V =
      ∑ i ∈ Finset.range n, B.indicator (fun _ ↦ (1 : ℝ)) (X i ω) / V := by
  simp only [nodeCountInRegion, Finset.sum_div]

/-- The Lebesgue measure of a 2D communication ball of radius `r ≥ 0` equals `π r²`
(`main.tex:161`). -/
theorem volume_commBall2D (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball c r) = commArea2D r := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_two, commArea2D]
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 2),
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr 2) Real.pi_pos.le)]
  ring

/-- The Lebesgue measure of a 3D communication ball of radius `r ≥ 0` equals `(4 / 3) π r³`. -/
theorem volume_commBall3D (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball c r) = commVolume3D r := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, commVolume3D]
  have hpi : 0 ≤ π * 4 / 3 := by positivity
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 3),
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr 3) hpi)]
  ring

/-- Formalization Note (`main.tex:161`, `arXiv:2105.02608`): the source text states that the
communication sphere of radius `r` has volume `(3 / 4) π r³`, whereas the true 3D Euclidean ball
volume is `(4 / 3) π r³ = (16 / 9) * ((3 / 4) π r³)`. For every `r > 0`, the two differ. -/
theorem volume_commBall3D_ratio_three_fourths (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball c r) = (16 / 9 : ℝ) * ((3 / 4 : ℝ) * π * r ^ 3) := by
  rw [volume_commBall3D c hr, commVolume3D]
  ring

/-- Compiling counterexample to the `(3 / 4) π r³` sphere-volume expression printed at
`main.tex:161`: for every center `c` in `ℝ³` and radius `r > 0`, the true communication ball
volume strictly exceeds `(3 / 4) π r³`. -/
theorem volume_commBall3D_ne_three_fourths (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball c r) ≠ (3 / 4 : ℝ) * π * r ^ 3 := by
  rw [volume_commBall3D c hr.le, commVolume3D]
  have hpos : 0 < π * r ^ 3 := mul_pos Real.pi_pos (pow_pos hr 3)
  linarith

/-- Simplified formula `commDensity2D n X Y r = n * (π r²) / (X * Y)` for positive dimensions. -/
theorem commDensity2D_eq (n : ℕ) {X Y r : ℝ} (hX : 0 < X) (hY : 0 < Y) (hr : 0 < r) :
    commDensity2D n X Y r = (n : ℝ) * commArea2D r / (X * Y) := by
  have hA : commArea2D r ≠ 0 := by
    rw [commArea2D]; exact (mul_pos Real.pi_pos (pow_pos hr 2)).ne'
  have hXY : X * Y ≠ 0 := (mul_pos hX hY).ne'
  rw [commDensity2D]
  field_simp [hA, hXY]

/-- Simplified formula `commDensity3D n X Y Z r = n * ((4 / 3) π r³) / (X * Y * Z)` for positive
dimensions. -/
theorem commDensity3D_eq (n : ℕ) {X Y Z r : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (hr : 0 < r) : commDensity3D n X Y Z r = (n : ℝ) * commVolume3D r / (X * Y * Z) := by
  have hV : commVolume3D r ≠ 0 := by
    rw [commVolume3D]; positivity
  have hXYZ : X * Y * Z ≠ 0 := (mul_pos (mul_pos hX hY) hZ).ne'
  rw [commDensity3D]
  field_simp [hV, hXYZ]

/-- Positivity of 2D communication density for `n ≥ 1` and positive parameters. -/
theorem commDensity2D_pos {n : ℕ} (hn : 0 < n) {X Y r : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hr : 0 < r) : 0 < commDensity2D n X Y r := by
  rw [commDensity2D_eq n hX hY hr, commArea2D]
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  positivity

/-- Positivity of 3D communication density for `n ≥ 1` and positive parameters. -/
theorem commDensity3D_pos {n : ℕ} (hn : 0 < n) {X Y Z r : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hZ : 0 < Z) (hr : 0 < r) : 0 < commDensity3D n X Y Z r := by
  rw [commDensity3D_eq n hX hY hZ hr, commVolume3D]
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  positivity

/-- 2D communication density is monotone in the communication range `r`. -/
theorem commDensity2D_mono_r (n : ℕ) {X Y r₁ r₂ : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    commDensity2D n X Y r₁ ≤ commDensity2D n X Y r₂ := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hle
  rw [commDensity2D_eq n hX hY hr₁, commDensity2D_eq n hX hY hr₂, commArea2D, commArea2D]
  have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := by nlinarith
  have hXY : 0 < X * Y := mul_pos hX hY
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le) (Nat.cast_nonneg n))
    hXY.le

/-- 3D communication density is monotone in the communication range `r`. -/
theorem commDensity3D_mono_r (n : ℕ) {X Y Z r₁ r₂ : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    commDensity3D n X Y Z r₁ ≤ commDensity3D n X Y Z r₂ := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hle
  rw [commDensity3D_eq n hX hY hZ hr₁, commDensity3D_eq n hX hY hZ hr₂,
    commVolume3D, commVolume3D]
  have hcb : r₁ ^ 3 ≤ r₂ ^ 3 := pow_le_pow_left₀ hr₁.le hle 3
  have hXYZ : 0 < X * Y * Z := mul_pos (mul_pos hX hY) hZ
  have h43pi : (0 : ℝ) ≤ (4 / 3 : ℝ) * π := by positivity
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcb h43pi) (Nat.cast_nonneg n))
    hXYZ.le

private lemma integrable_indicator_comp {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} (hX : AEMeasurable X P)
    {B : Set α} (hB : MeasurableSet B) :
    Integrable (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (X ω)) P := by
  refine Integrable.of_bound ?_ 1 ?_
  · have hm : Measurable (B.indicator (fun _ ↦ (1 : ℝ))) :=
      measurable_const.indicator hB
    exact (hm.comp_aemeasurable hX).aestronglyMeasurable
  · refine ae_of_all _ fun ω ↦ ?_
    by_cases h : X ω ∈ B <;> simp [h]

private lemma integral_indicator_comp {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → α} (hX : AEMeasurable X P)
    {B : Set α} (hB : MeasurableSet B) :
    ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (X ω) ∂P = P.real (X ⁻¹' B) := by
  have hm : AEStronglyMeasurable (B.indicator (1 : α → ℝ)) (P.map X) :=
    (measurable_const.indicator hB).aestronglyMeasurable
  change ∫ ω, B.indicator (1 : α → ℝ) (X ω) ∂P = P.real (X ⁻¹' B)
  rw [← integral_map hX hm, MeasureTheory.integral_indicator_one hB, Measure.real,
    Measure.map_apply_of_aemeasurable hX hB, Measure.real]

/-- Expected number of identically distributed nodes inside a measurable region `B` equals
`n * P(X 0 ∈ B)`. -/
theorem integral_nodeCountInRegion_eq {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → α}
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {B : Set α} (hB : MeasurableSet B) (n : ℕ) :
    ∫ ω, nodeCountInRegion X n B ω ∂P = (n : ℝ) * P.real (X 0 ⁻¹' B) := by
  simp only [nodeCountInRegion]
  rw [integral_finsetSum]
  · have hterm : ∀ i ∈ Finset.range n,
        ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) (X i ω) ∂P = P.real (X 0 ⁻¹' B) := by
      intro i _
      have hi_meas : AEMeasurable (X i) P := (hident i).aemeasurable_fst
      have h0_meas : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
      rw [integral_indicator_comp hi_meas hB]
      have hmap := (hident i).map_eq
      have h1 : P (X i ⁻¹' B) = (P.map (X i)) B :=
        (Measure.map_apply_of_aemeasurable hi_meas hB).symm
      have h2 : P (X 0 ⁻¹' B) = (P.map (X 0)) B :=
        (Measure.map_apply_of_aemeasurable h0_meas hB).symm
      simp only [Measure.real, h1, h2, hmap]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro i _
    exact integrable_indicator_comp (hident i).aemeasurable_fst hB

private lemma measureReal_uniform_subset {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X0 : Ω → EuclideanSpace ℝ (Fin d)}
    {D B : Set (EuclideanSpace ℝ (Fin d))}
    (hX0 : AEMeasurable X0 P)
    (hunif : P.map X0 = (volume D)⁻¹ • volume.restrict D)
    (hB : MeasurableSet B) (hBD : B ⊆ D) :
    P.real (X0 ⁻¹' B) = volume.real B / volume.real D := by
  have hpre : P (X0 ⁻¹' B) = (P.map X0) B := (Measure.map_apply_of_aemeasurable hX0 hB).symm
  rw [Measure.real, hpre, hunif, smul_apply, smul_eq_mul,
    Measure.restrict_apply hB, Set.inter_eq_left.mpr hBD]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, Measure.real, Measure.real, inv_mul_eq_div]

/-- **Probabilistic justification of 2D communication density (`main.tex:161`)**: when `n`
identically distributed nodes are uniformly distributed over a 2D region `D` of area `X * Y > 0`,
the expected number of nodes inside any communication disk `Metric.ball c r ⊆ D` equals
`commDensity2D n X Y r`. -/
theorem integral_nodeCountInRegion_uniform_2D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {D : Set (EuclideanSpace ℝ (Fin 2))} {c : EuclideanSpace ℝ (Fin 2)}
    {W H r : ℝ} (hW : 0 < W) (hH : 0 < H) (hr : 0 < r)
    (hunif : P.map (X 0) = (volume D)⁻¹ • volume.restrict D)
    (hD_vol : volume D = ENNReal.ofReal (W * H))
    (hball : Metric.ball c r ⊆ D) (n : ℕ) :
    ∫ ω, nodeCountInRegion X n (Metric.ball c r) ω ∂P = commDensity2D n W H r := by
  have hWH : 0 < W * H := mul_pos hW hH
  have hD_real : volume.real D = W * H := by
    rw [Measure.real, hD_vol, ENNReal.toReal_ofReal hWH.le]
  rw [integral_nodeCountInRegion_eq hident Metric.isOpen_ball.measurableSet n,
    measureReal_uniform_subset (hident 0).aemeasurable_fst hunif
      Metric.isOpen_ball.measurableSet hball,
    volume_commBall2D c hr.le, hD_real, commDensity2D_eq n hW hH hr, mul_div_assoc]

/-- **Probabilistic justification of 3D communication density (`main.tex:161`)**: when `n`
identically distributed UAVs are uniformly distributed over a 3D region `D` of volume
`X * Y * Z > 0`, the expected number of UAVs inside any communication sphere `Metric.ball c r ⊆ D`
equals `commDensity3D n X Y Z r`. -/
theorem integral_nodeCountInRegion_uniform_3D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin 3)}
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {D : Set (EuclideanSpace ℝ (Fin 3))} {c : EuclideanSpace ℝ (Fin 3)}
    {W H L r : ℝ} (hW : 0 < W) (hH : 0 < H) (hL : 0 < L) (hr : 0 < r)
    (hunif : P.map (X 0) = (volume D)⁻¹ • volume.restrict D)
    (hD_vol : volume D = ENNReal.ofReal (W * H * L))
    (hball : Metric.ball c r ⊆ D) (n : ℕ) :
    ∫ ω, nodeCountInRegion X n (Metric.ball c r) ω ∂P = commDensity3D n W H L r := by
  have hWHL : 0 < W * H * L := mul_pos (mul_pos hW hH) hL
  have hD_real : volume.real D = W * H * L := by
    rw [Measure.real, hD_vol, ENNReal.toReal_ofReal hWHL.le]
  rw [integral_nodeCountInRegion_eq hident Metric.isOpen_ball.measurableSet n,
    measureReal_uniform_subset (hident 0).aemeasurable_fst hunif
      Metric.isOpen_ball.measurableSet hball,
    volume_commBall3D c hr.le, hD_real, commDensity3D_eq n hW hH hL hr, mul_div_assoc]

/-- Concrete witness using the Table 1 simulation parameters (`main.tex:206-209`): `n = 100`
nodes in a `500 × 500 × 100` m domain with range `r = 50` m, verifying positive 2D/3D
communication densities and the `(3 / 4) π r³ ≠ (4 / 3) π r³` discrepancy. -/
theorem communicationDensity_witness_table1 :
    commDensity2D 100 500 500 50 = π ∧
    commDensity3D 100 500 500 100 50 = (2 / 3 : ℝ) * π ∧
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 50) ≠ (3 / 4 : ℝ) * π * 50 ^ 3 := by
  refine ⟨?_, ?_, volume_commBall3D_ne_three_fourths 0 (by norm_num)⟩
  · rw [commDensity2D_eq 100 (by norm_num) (by norm_num) (by norm_num), commArea2D]
    ring
  · rw [commDensity3D_eq 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num), commVolume3D]
    ring

end Papers.arxiv_2105_02608
