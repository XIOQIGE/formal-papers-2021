module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsolt Páles and Mátyás Kocsis,
   "Hutchinson's Theorem in Semimetric Spaces", arXiv:2111.15553v1,
   https://arxiv.org/abs/2111.15553. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.RegularSemimetric
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Tactic

/-!
# Semimetric Spaces, Triangle Functions, and Hausdorff's Compactness Theorem

Formalization of Section 2 of Zsolt Páles and Mátyás Kocsis, *"Hutchinson's Theorem in Semimetric
Spaces"* (`arXiv:2111.15553v1`, `main.tex`). Builds on
`PaperLib.Topology.MetricSpace.RegularSemimetric` (`Metric.IsSemimetric`,
`Metric.IsRegularSemimetric`, `Metric.semimetricTriangleModulus`, `Metric.semimetricTopology`,
`Metric.IsSemimetricCauchy`, `Metric.IsSemimetricComplete`).

## Main declarations

- `Papers.arxiv_2111_15553.IsTriangleFunction`,
  `Papers.arxiv_2111_15553.IsRealTriangleFunction`,
  `Papers.arxiv_2111_15553.IsRegularTriangleFunction`:
  extended-real and real-valued triangle functions for a semimetric $d$, optimality of the basic
  triangle function `Metric.semimetricTriangleModulus`, regularity equivalence, and sufficient
  upper-semicontinuity criterion for real-valued triangle functions.
- `Papers.arxiv_2111_15553.semimetricEDiam`, `Papers.arxiv_2111_15553.IsSemimetricBounded`,
  `Papers.arxiv_2111_15553.semimetricDiam`, `Papers.arxiv_2111_15553.semimetricBall`:
  extended/real diameter, boundedness, and open $d$-balls.
- `Papers.arxiv_2111_15553.isRegularSemimetric_iff_tendsto_iSup_semimetricEDiam`,
  `Papers.arxiv_2111_15553.IsRegularSemimetric.tendsto_unique`,
  `Papers.arxiv_2111_15553.IsRegularSemimetric.isSemimetricCauchy_of_tendsto`: characterization of
  regularity via vanishing ball diameters and sequential uniqueness/Cauchy properties.
- `Papers.arxiv_2111_15553.IsSemimetric.mem_of_isClosed_semimetricTopology_of_tendsto`,
  `Papers.arxiv_2111_15553.IsRegularSemimetric.semimetricBall_subset_interior`,
  `Papers.arxiv_2111_15553.IsSemimetricLipschitz`,
  `Papers.arxiv_2111_15553.IsSemimetricLipschitz.continuous`: sequential closedness, interior ball
  containment, Hausdorffness, and continuity of Lipschitzian maps.
- `Papers.arxiv_2111_15553.IsSemimetricTotallyBounded`,
  `Papers.arxiv_2111_15553.SemimetricTotallyBoundedSets`,
  `Papers.arxiv_2111_15553.SemimetricCompacts`,
  `Papers.arxiv_2111_15553.IsRegularSemimetric.isCompact_semimetricTopology_iff`,
  `Papers.arxiv_2111_15553.SemimetricCompacts.equivTotallyBoundedSets`: total boundedness,
  $\mathscr{T}(X)$, $\mathscr{K}(X)$, and Hausdorff's theorem characterizing compact sets in
  complete regular semimetric spaces.

## Source correspondence

- `main.tex` (Section 2):
  - Eq. (2): `Papers.arxiv_2111_15553.semimetricTriangleModulus_eq_paper`,
    `Papers.arxiv_2111_15553.IsSemimetric.isTriangleFunction_semimetricTriangleModulus`,
    `Papers.arxiv_2111_15553.semimetricTriangleModulus_le_of_isTriangleFunction`,
    `Papers.arxiv_2111_15553.isRegularSemimetric_iff_exists_isRegularTriangleFunction`.
  - Lemma 1 (Eq. (3)):
    `Papers.arxiv_2111_15553.isRegularSemimetric_iff_tendsto_iSup_semimetricEDiam`,
    `Papers.arxiv_2111_15553.IsRegularSemimetric.tendsto_unique`,
    `Papers.arxiv_2111_15553.IsRegularSemimetric.isSemimetricCauchy_of_tendsto`.
  - Lemma 2:
    `Papers.arxiv_2111_15553.IsSemimetric.mem_of_isClosed_semimetricTopology_of_tendsto`,
    `Papers.arxiv_2111_15553.IsRegularSemimetric.semimetricBall_subset_interior`,
    `Papers.arxiv_2111_15553.IsRegularSemimetric.t2Space_semimetricTopology`.
  - Eq. (4) and Lemma 3:
    `Papers.arxiv_2111_15553.IsSemimetricLipschitz`,
    `Papers.arxiv_2111_15553.IsSemimetricLipschitz.continuous`.
  - Theorem 4:
    `Papers.arxiv_2111_15553.IsRegularSemimetric.isCompact_semimetricTopology_iff`,
    `Papers.arxiv_2111_15553.SemimetricCompacts.equivTotallyBoundedSets`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2111_15553

/-! ### Triangle functions and regularity -/

section TriangleFunctions

variable {X : Type*}

/-- A function $\Phi : \mathbb{R}_+^2 \to \overline{\mathbb{R}}_+$ is a *triangle function* for
$d : X \to X \to \mathbb{R}$ if on $[0, \infty)^2$ it is symmetric, nondecreasing in both
arguments, satisfies $\Phi(0, 0) = 0$, and satisfies $d(x, y) \le \Phi(d(x, z), d(z, y))$ for all
$x, y, z \in X$. -/
def IsTriangleFunction (d : X → X → ℝ) (Φ : ℝ → ℝ → ℝ≥0∞) : Prop :=
  (∀ u ≥ 0, ∀ v ≥ 0, Φ u v = Φ v u) ∧
    (∀ ⦃u₁ u₂ v₁ v₂ : ℝ⦄, 0 ≤ u₁ → 0 ≤ v₁ → u₁ ≤ u₂ → v₁ ≤ v₂ → Φ u₁ v₁ ≤ Φ u₂ v₂) ∧
      Φ 0 0 = 0 ∧ ∀ x y z : X, ENNReal.ofReal (d x y) ≤ Φ (d x z) (d z y)

/-- Equational unfolding of `Papers.arxiv_2111_15553.IsTriangleFunction`. -/
theorem isTriangleFunction_def (d : X → X → ℝ) (Φ : ℝ → ℝ → ℝ≥0∞) :
    IsTriangleFunction d Φ =
      ((∀ u ≥ 0, ∀ v ≥ 0, Φ u v = Φ v u) ∧
        (∀ ⦃u₁ u₂ v₁ v₂ : ℝ⦄, 0 ≤ u₁ → 0 ≤ v₁ → u₁ ≤ u₂ → v₁ ≤ v₂ → Φ u₁ v₁ ≤ Φ u₂ v₂) ∧
          Φ 0 0 = 0 ∧ ∀ x y z : X, ENNReal.ofReal (d x y) ≤ Φ (d x z) (d z y)) := rfl

/-- Logical characterization of `Papers.arxiv_2111_15553.IsTriangleFunction`. -/
@[simp, grind =]
theorem isTriangleFunction_iff {d : X → X → ℝ} {Φ : ℝ → ℝ → ℝ≥0∞} :
    IsTriangleFunction d Φ ↔
      (∀ u ≥ 0, ∀ v ≥ 0, Φ u v = Φ v u) ∧
        (∀ ⦃u₁ u₂ v₁ v₂ : ℝ⦄, 0 ≤ u₁ → 0 ≤ v₁ → u₁ ≤ u₂ → v₁ ≤ v₂ → Φ u₁ v₁ ≤ Φ u₂ v₂) ∧
          Φ 0 0 = 0 ∧ ∀ x y z : X, ENNReal.ofReal (d x y) ≤ Φ (d x z) (d z y) := Iff.rfl

lemma IsTriangleFunction.symm {d : X → X → ℝ} {Φ : ℝ → ℝ → ℝ≥0∞}
    (hΦ : IsTriangleFunction d Φ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : Φ u v = Φ v u :=
  hΦ.1 u hu v hv

lemma IsTriangleFunction.mono {d : X → X → ℝ} {Φ : ℝ → ℝ → ℝ≥0∞}
    (hΦ : IsTriangleFunction d Φ) {u₁ u₂ v₁ v₂ : ℝ} (hu : 0 ≤ u₁) (hv : 0 ≤ v₁)
    (hu' : u₁ ≤ u₂) (hv' : v₁ ≤ v₂) : Φ u₁ v₁ ≤ Φ u₂ v₂ :=
  hΦ.2.1 hu hv hu' hv'

lemma IsTriangleFunction.zero_zero {d : X → X → ℝ} {Φ : ℝ → ℝ → ℝ≥0∞}
    (hΦ : IsTriangleFunction d Φ) : Φ 0 0 = 0 := hΦ.2.2.1

lemma IsTriangleFunction.triangle {d : X → X → ℝ} {Φ : ℝ → ℝ → ℝ≥0∞}
    (hΦ : IsTriangleFunction d Φ) (x y z : X) :
    ENNReal.ofReal (d x y) ≤ Φ (d x z) (d z y) := hΦ.2.2.2 x y z

/-- Real-valued triangle function $\Phi : \mathbb{R}_+^2 \to \mathbb{R}_+$ for $d$. -/
def IsRealTriangleFunction (d : X → X → ℝ) (Φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ u ≥ 0, ∀ v ≥ 0, 0 ≤ Φ u v) ∧
    (∀ u ≥ 0, ∀ v ≥ 0, Φ u v = Φ v u) ∧
      (∀ ⦃u₁ u₂ v₁ v₂ : ℝ⦄, 0 ≤ u₁ → 0 ≤ v₁ → u₁ ≤ u₂ → v₁ ≤ v₂ → Φ u₁ v₁ ≤ Φ u₂ v₂) ∧
        Φ 0 0 = 0 ∧ ∀ x y z : X, d x y ≤ Φ (d x z) (d z y)

/-- Equational unfolding of `Papers.arxiv_2111_15553.IsRealTriangleFunction`. -/
theorem isRealTriangleFunction_def (d : X → X → ℝ) (Φ : ℝ → ℝ → ℝ) :
    IsRealTriangleFunction d Φ =
      ((∀ u ≥ 0, ∀ v ≥ 0, 0 ≤ Φ u v) ∧
        (∀ u ≥ 0, ∀ v ≥ 0, Φ u v = Φ v u) ∧
          (∀ ⦃u₁ u₂ v₁ v₂ : ℝ⦄, 0 ≤ u₁ → 0 ≤ v₁ → u₁ ≤ u₂ → v₁ ≤ v₂ → Φ u₁ v₁ ≤ Φ u₂ v₂) ∧
            Φ 0 0 = 0 ∧ ∀ x y z : X, d x y ≤ Φ (d x z) (d z y)) := rfl

/-- Logical characterization of `Papers.arxiv_2111_15553.IsRealTriangleFunction`. -/
@[simp, grind =]
theorem isRealTriangleFunction_iff {d : X → X → ℝ} {Φ : ℝ → ℝ → ℝ} :
    IsRealTriangleFunction d Φ ↔
      (∀ u ≥ 0, ∀ v ≥ 0, 0 ≤ Φ u v) ∧
        (∀ u ≥ 0, ∀ v ≥ 0, Φ u v = Φ v u) ∧
          (∀ ⦃u₁ u₂ v₁ v₂ : ℝ⦄, 0 ≤ u₁ → 0 ≤ v₁ → u₁ ≤ u₂ → v₁ ≤ v₂ → Φ u₁ v₁ ≤ Φ u₂ v₂) ∧
            Φ 0 0 = 0 ∧ ∀ x y z : X, d x y ≤ Φ (d x z) (d z y) := Iff.rfl

lemma IsRealTriangleFunction.nonneg {d : X → X → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRealTriangleFunction d Φ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ Φ u v :=
  hΦ.1 u hu v hv

lemma IsRealTriangleFunction.symm {d : X → X → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRealTriangleFunction d Φ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : Φ u v = Φ v u :=
  hΦ.2.1 u hu v hv

lemma IsRealTriangleFunction.mono {d : X → X → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRealTriangleFunction d Φ) {u₁ u₂ v₁ v₂ : ℝ} (hu : 0 ≤ u₁) (hv : 0 ≤ v₁)
    (hu' : u₁ ≤ u₂) (hv' : v₁ ≤ v₂) : Φ u₁ v₁ ≤ Φ u₂ v₂ :=
  hΦ.2.2.1 hu hv hu' hv'

lemma IsRealTriangleFunction.zero_zero {d : X → X → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRealTriangleFunction d Φ) : Φ 0 0 = 0 := hΦ.2.2.2.1

lemma IsRealTriangleFunction.triangle {d : X → X → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRealTriangleFunction d Φ) (x y z : X) : d x y ≤ Φ (d x z) (d z y) :=
  hΦ.2.2.2.2 x y z

/-- Every real-valued triangle function induces an extended-real triangle function via
`ENNReal.ofReal`. -/
theorem IsRealTriangleFunction.toIsTriangleFunction {d : X → X → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRealTriangleFunction d Φ) :
    IsTriangleFunction d (fun u v ↦ ENNReal.ofReal (Φ u v)) :=
  ⟨fun u hu v hv ↦ congrArg ENNReal.ofReal (hΦ.symm hu hv),
    fun _ _ _ _ hu hv hu' hv' ↦ ENNReal.ofReal_le_ofReal (hΦ.mono hu hv hu' hv'),
    by simp [hΦ.zero_zero], fun x y z ↦ ENNReal.ofReal_le_ofReal (hΦ.triangle x y z)⟩

/-- A triangle function $\Phi : \mathbb{R}_+^2 \to \overline{\mathbb{R}}_+$ is *regular* if it is
continuous at $(0, 0)$ within $[0, \infty)^2$. -/
def IsRegularTriangleFunction (Φ : ℝ → ℝ → ℝ≥0∞) : Prop :=
  ContinuousWithinAt (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (0, 0)

/-- Equational unfolding of `Papers.arxiv_2111_15553.IsRegularTriangleFunction`. -/
theorem isRegularTriangleFunction_def (Φ : ℝ → ℝ → ℝ≥0∞) :
    IsRegularTriangleFunction Φ =
      ContinuousWithinAt (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (0, 0) := rfl

/-- Logical characterization of `Papers.arxiv_2111_15553.IsRegularTriangleFunction`. -/
@[simp, grind =]
theorem isRegularTriangleFunction_iff {Φ : ℝ → ℝ → ℝ≥0∞} :
    IsRegularTriangleFunction Φ ↔
      ContinuousWithinAt (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (0, 0) := Iff.rfl

/-- Agreement between `Metric.semimetricTriangleModulus` and the paper's basic triangle function
formula $\sup\{d(x, y) \mid \exists p \in X : d(p, x) \le u,\, d(p, y) \le v\}$. -/
theorem semimetricTriangleModulus_eq_paper {d : X → X → ℝ} (hd : IsSemimetric d) (u v : ℝ) :
    semimetricTriangleModulus d u v =
      ⨆ (x : X) (y : X) (_ : ∃ p : X, d p x ≤ u ∧ d p y ≤ v), ENNReal.ofReal (d x y) := by
  refine le_antisymm ?_ ?_
  · rw [semimetricTriangleModulus_def]
    refine iSup_le fun x ↦ iSup_le fun p ↦ iSup_le fun y ↦ iSup_le fun hxp ↦
      iSup_le fun hpy ↦ ?_
    exact le_iSup_of_le (α := ℝ≥0∞) x <| le_iSup_of_le (α := ℝ≥0∞) y <|
      le_iSup_of_le (α := ℝ≥0∞) ⟨p, by rwa [hd.comm p x], hpy⟩ le_rfl
  · refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun ⟨p, hpx, hpy⟩ ↦ ?_
    exact ofReal_le_semimetricTriangleModulus (by rwa [hd.comm x p]) hpy

/-- The basic triangle function `Metric.semimetricTriangleModulus d` is a triangle function for
every semimetric $d$. -/
theorem IsSemimetric.isTriangleFunction_semimetricTriangleModulus {d : X → X → ℝ}
    (hd : IsSemimetric d) : IsTriangleFunction d (semimetricTriangleModulus d) := by
  refine ⟨fun u _ v _ ↦ semimetricTriangleModulus_symm hd.comm u v,
    fun _ _ _ _ _ _ hu hv ↦ semimetricTriangleModulus_mono hu hv,
    semimetricTriangleModulus_zero_zero hd, fun x y z ↦ ?_⟩
  exact ofReal_le_semimetricTriangleModulus le_rfl le_rfl

/-- Optimality of the basic triangle function: every triangle function $\Phi$ for $d$ dominates
`Metric.semimetricTriangleModulus d` on $[0, \infty)^2$. -/
theorem semimetricTriangleModulus_le_of_isTriangleFunction {d : X → X → ℝ}
    (hd : IsSemimetric d) {Φ : ℝ → ℝ → ℝ≥0∞} (hΦ : IsTriangleFunction d Φ) (u v : ℝ) :
    semimetricTriangleModulus d u v ≤ Φ u v := by
  rw [semimetricTriangleModulus_def]
  refine iSup_le fun x ↦ iSup_le fun p ↦ iSup_le fun y ↦ iSup_le fun hxp ↦
    iSup_le fun hpy ↦ ?_
  exact (hΦ.triangle x y p).trans (hΦ.mono (hd.nonneg x p) (hd.nonneg p y) hxp hpy)

/-- If $\Phi$ is a regular triangle function for a semimetric $d$, then $d$ is regular and
`Metric.semimetricTriangleModulus d` is regular. -/
theorem IsRegularTriangleFunction.isRegularSemimetric {d : X → X → ℝ} (hd : IsSemimetric d)
    {Φ : ℝ → ℝ → ℝ≥0∞} (hΦ : IsTriangleFunction d Φ) (hreg : IsRegularTriangleFunction Φ) :
    IsRegularSemimetric d := by
  rw [isRegularSemimetric_iff_tendsto_triangleModulus_diag]
  refine ⟨hd, ?_⟩
  have hdiag : Tendsto (fun r : ℝ ↦ (r, r)) (𝓝[>] 0) (𝓝[Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)] (0, 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_id.prodMk continuous_id).continuousAt.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact ⟨hr.le, hr.le⟩
  have hΦ_tend : Tendsto (fun r : ℝ ↦ Φ r r) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (Function.uncurry Φ ∘ fun r : ℝ ↦ (r, r)) (𝓝[>] 0) (𝓝 (Φ 0 0)) :=
      hreg.tendsto.comp hdiag
    simpa only [Function.comp_def, Function.uncurry_apply_pair, hΦ.zero_zero] using h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hΦ_tend
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with r (_hr : 0 < r)
  exact semimetricTriangleModulus_le_of_isTriangleFunction hd hΦ r r

/-- In a regular semimetric space, the basic triangle function `Metric.semimetricTriangleModulus d`
is regular. -/
theorem IsRegularSemimetric.isRegularTriangleFunction_semimetricTriangleModulus {d : X → X → ℝ}
    (hd : IsRegularSemimetric d) : IsRegularTriangleFunction (semimetricTriangleModulus d) :=
  ((isRegularSemimetric_iff_continuousAt_triangleModulus.mp hd).2).continuousWithinAt

/-- A semimetric space $(X, d)$ is regular if and only if it admits a regular triangle function. -/
theorem isRegularSemimetric_iff_exists_isRegularTriangleFunction {d : X → X → ℝ}
    (hd : IsSemimetric d) :
    IsRegularSemimetric d ↔
      ∃ Φ : ℝ → ℝ → ℝ≥0∞, IsTriangleFunction d Φ ∧ IsRegularTriangleFunction Φ :=
  ⟨fun hreg ↦ ⟨semimetricTriangleModulus d,
      IsSemimetric.isTriangleFunction_semimetricTriangleModulus hd,
      IsRegularSemimetric.isRegularTriangleFunction_semimetricTriangleModulus hreg⟩,
    fun ⟨_, hΦ, hreg⟩ ↦ hreg.isRegularSemimetric hd hΦ⟩

/-- Every upper semicontinuous real-valued triangle function $\Phi : \mathbb{R}_+^2 \to
\mathbb{R}_+$ is regular (continuous at $(0, 0)$ within $[0, \infty)^2$) and renders $(X, d)$
regular. -/
theorem IsRealTriangleFunction.isRegularSemimetric_of_upperSemicontinuousOn {d : X → X → ℝ}
    (hd : IsSemimetric d) {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ)
    (husc : UpperSemicontinuousOn (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))) :
    IsRegularSemimetric d := by
  have hΦ_cont : ContinuousWithinAt (Function.uncurry Φ) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (0, 0) := by
    rw [ContinuousWithinAt, Function.uncurry_apply_pair, hΦ.zero_zero, tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact ha.trans_le (hΦ.nonneg hp.1 hp.2)
    · have h0 : (0, 0) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := ⟨le_rfl, le_rfl⟩
      have hu := husc (0, 0) h0 b (by simpa [hΦ.zero_zero] using hb)
      exact hu
  have hreg : IsRegularTriangleFunction (fun u v ↦ ENNReal.ofReal (Φ u v)) := by
    exact (ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt hΦ_cont)
  exact hreg.isRegularSemimetric hd hΦ.toIsTriangleFunction

end TriangleFunctions

/-! ### Balls, diameters, boundedness, and regularity via ball diameters -/

section BallsAndDiameters

variable {X : Type*}

/-- Extended-real diameter $\mathrm{diam}(A) = \sup\{d(x, y) \mid x, y \in A\}$ of $A \subseteq X$.
-/
noncomputable def semimetricEDiam (d : X → X → ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨆ (x ∈ A) (y ∈ A), ENNReal.ofReal (d x y)

/-- Equational unfolding of `Papers.arxiv_2111_15553.semimetricEDiam`. -/
theorem semimetricEDiam_def (d : X → X → ℝ) (A : Set X) :
    semimetricEDiam d A = ⨆ (x ∈ A) (y ∈ A), ENNReal.ofReal (d x y) := rfl

/-- Boundedness predicate for a subset $A \subseteq X$ with respect to $d$: $\mathrm{diam}(A) <
\infty$. -/
def IsSemimetricBounded (d : X → X → ℝ) (A : Set X) : Prop :=
  semimetricEDiam d A < ⊤

/-- Equational unfolding of `Papers.arxiv_2111_15553.IsSemimetricBounded`. -/
theorem isSemimetricBounded_def (d : X → X → ℝ) (A : Set X) :
    IsSemimetricBounded d A = (semimetricEDiam d A < ⊤) := rfl

/-- Logical characterization of `Papers.arxiv_2111_15553.IsSemimetricBounded`. -/
@[simp, grind =]
theorem isSemimetricBounded_iff {d : X → X → ℝ} {A : Set X} :
    IsSemimetricBounded d A ↔ semimetricEDiam d A < ⊤ := Iff.rfl

/-- Real-valued diameter of $A \subseteq X$ (meaningful when `IsSemimetricBounded d A`). -/
noncomputable def semimetricDiam (d : X → X → ℝ) (A : Set X) : ℝ :=
  (semimetricEDiam d A).toReal

/-- Equational unfolding of `Papers.arxiv_2111_15553.semimetricDiam`. -/
theorem semimetricDiam_def (d : X → X → ℝ) (A : Set X) :
    semimetricDiam d A = (semimetricEDiam d A).toReal := rfl

/-- Open $d$-ball $\mathscr{B}(p, r) = \{x \in X \mid d(x, p) < r\}$ for $r \in [0, \infty]$. -/
def semimetricBall (d : X → X → ℝ) (p : X) (r : ℝ≥0∞) : Set X :=
  {x | ENNReal.ofReal (d x p) < r}

/-- Equational unfolding of `Papers.arxiv_2111_15553.semimetricBall`. -/
theorem semimetricBall_def (d : X → X → ℝ) (p : X) (r : ℝ≥0∞) :
    semimetricBall d p r = {x | ENNReal.ofReal (d x p) < r} := rfl

/-- Membership characterization for `Papers.arxiv_2111_15553.semimetricBall`. -/
@[simp, grind =]
theorem mem_semimetricBall_iff {d : X → X → ℝ} {p x : X} {r : ℝ≥0∞} :
    x ∈ semimetricBall d p r ↔ ENNReal.ofReal (d x p) < r := Iff.rfl

/-- Membership in a finite-radius `Papers.arxiv_2111_15553.semimetricBall` with $r > 0$. -/
theorem mem_semimetricBall_ofReal {d : X → X → ℝ} {p x : X} {r : ℝ} (hr : 0 < r) :
    x ∈ semimetricBall d p (ENNReal.ofReal r) ↔ d x p < r :=
  ENNReal.ofReal_lt_ofReal_iff hr

/-- A `Papers.arxiv_2111_15553.semimetricBall` of radius $\infty$ is the whole space $X$. -/
@[simp]
theorem semimetricBall_top (d : X → X → ℝ) (p : X) : semimetricBall d p ⊤ = Set.univ := by
  ext x
  simp [ENNReal.ofReal_lt_top]

/-- Monotonicity of `Papers.arxiv_2111_15553.semimetricBall` with respect to the radius. -/
lemma semimetricBall_mono {d : X → X → ℝ} (p : X) {r₁ r₂ : ℝ≥0∞} (hr : r₁ ≤ r₂) :
    semimetricBall d p r₁ ⊆ semimetricBall d p r₂ :=
  fun _ hx ↦ lt_of_lt_of_le hx hr

/-- Every point belongs to its open $d$-ball of strictly positive radius. -/
lemma IsSemimetric.mem_semimetricBall_self {d : X → X → ℝ} (hd : IsSemimetric d) (p : X)
    {r : ℝ≥0∞} (hr : 0 < r) : p ∈ semimetricBall d p r := by
  simpa [mem_semimetricBall_iff, hd.self p] using hr

lemma semimetricEDiam_empty (d : X → X → ℝ) :
    semimetricEDiam d (∅ : Set X) = 0 := by
  simp [semimetricEDiam_def]

lemma IsSemimetric.semimetricEDiam_singleton {d : X → X → ℝ} (hd : IsSemimetric d) (x : X) :
    semimetricEDiam d ({x} : Set X) = 0 := by
  simp [semimetricEDiam_def, hd.self x]

lemma isSemimetricBounded_singleton {d : X → X → ℝ} (hd : IsSemimetric d) (x : X) :
    IsSemimetricBounded d ({x} : Set X) := by
  simp [IsSemimetricBounded, IsSemimetric.semimetricEDiam_singleton hd x]

lemma semimetricEDiam_le_of_forall_le {d : X → X → ℝ} {A : Set X} {M : ℝ≥0∞}
    (hM : ∀ x ∈ A, ∀ y ∈ A, ENNReal.ofReal (d x y) ≤ M) :
    semimetricEDiam d A ≤ M :=
  iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ hM x hx y hy

lemma ofReal_dist_le_semimetricEDiam {d : X → X → ℝ} {A : Set X} {x y : X}
    (hx : x ∈ A) (hy : y ∈ A) : ENNReal.ofReal (d x y) ≤ semimetricEDiam d A :=
  le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)

/-- A subset is `IsSemimetricBounded d A` iff all pairwise distances in $A$ are bounded by some
real constant $M \ge 0$. -/
theorem isSemimetricBounded_iff_exists {d : X → X → ℝ} {A : Set X} :
    IsSemimetricBounded d A ↔ ∃ M ≥ 0, ∀ x ∈ A, ∀ y ∈ A, d x y ≤ M := by
  constructor
  · intro h
    refine ⟨semimetricDiam d A, ENNReal.toReal_nonneg, fun x hx y hy ↦ ?_⟩
    have hle := ofReal_dist_le_semimetricEDiam (d := d) hx hy
    exact (ENNReal.ofReal_le_iff_le_toReal h.ne).mp hle
  · rintro ⟨M, _, hM⟩
    exact lt_of_le_of_lt
      (semimetricEDiam_le_of_forall_le fun x hx y hy ↦ ENNReal.ofReal_le_ofReal (hM x hx y hy))
      (ENNReal.ofReal_lt_top (r := M))

lemma IsSemimetricBounded.dist_le_semimetricDiam {d : X → X → ℝ} {A : Set X}
    (hA : IsSemimetricBounded d A) {x y : X} (hx : x ∈ A) (hy : y ∈ A) :
    d x y ≤ semimetricDiam d A :=
  (ENNReal.ofReal_le_iff_le_toReal hA.ne).mp (ofReal_dist_le_semimetricEDiam hx hy)

lemma IsSemimetricBounded.semimetricDiam_nonneg {d : X → X → ℝ} {A : Set X} :
    0 ≤ semimetricDiam d A := ENNReal.toReal_nonneg

lemma IsSemimetricBounded.semimetricDiam_le_of_forall_le {d : X → X → ℝ} {A : Set X} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ x ∈ A, ∀ y ∈ A, d x y ≤ M) :
    semimetricDiam d A ≤ M := by
  have hle : semimetricEDiam d A ≤ ENNReal.ofReal M :=
    semimetricEDiam_le_of_forall_le fun x hx y hy ↦ ENNReal.ofReal_le_ofReal (hM x hx y hy)
  exact ENNReal.toReal_le_of_le_ofReal hM0 hle

/-- Characterization of regularity (Lemma 1, Eq. (3)): a semimetric space $(X, d)$ is regular
if and only if $\lim_{r \to 0^+} \sup_{p \in X} \mathrm{diam} \, \mathscr{B}(p, r) = 0$. -/
theorem isRegularSemimetric_iff_tendsto_iSup_semimetricEDiam {d : X → X → ℝ}
    (hd : IsSemimetric d) :
    IsRegularSemimetric d ↔
      Tendsto (fun r : ℝ ↦ ⨆ p : X, semimetricEDiam d (semimetricBall d p (ENNReal.ofReal r)))
        (𝓝[>] 0) (𝓝 0) := by
  rw [isRegularSemimetric_iff_tendsto_triangleModulus_diag, and_iff_right hd]
  have hle_right : ∀ r : ℝ, 0 < r →
      (⨆ p : X, semimetricEDiam d (semimetricBall d p (ENNReal.ofReal r))) ≤
        semimetricTriangleModulus d r r := by
    intro r hr
    refine iSup_le fun p ↦ semimetricEDiam_le_of_forall_le fun x hx y hy ↦ ?_
    rw [mem_semimetricBall_ofReal hr] at hx hy
    exact ofReal_le_semimetricTriangleModulus hx.le (by rw [hd.comm p y]; exact hy.le)
  have hle_left : ∀ r : ℝ, 0 < r →
      semimetricTriangleModulus d (r / 2) (r / 2) ≤
        ⨆ p : X, semimetricEDiam d (semimetricBall d p (ENNReal.ofReal r)) := by
    intro r hr
    rw [semimetricTriangleModulus_def]
    refine iSup_le fun x ↦ iSup_le fun p ↦ iSup_le fun y ↦ iSup_le fun hxp ↦
      iSup_le fun hpy ↦ ?_
    have hxp' : d x p < r := hxp.trans_lt (half_lt_self hr)
    have hyp' : d y p < r := by rw [hd.comm y p]; exact hpy.trans_lt (half_lt_self hr)
    refine le_iSup_of_le p ?_
    exact ofReal_dist_le_semimetricEDiam
      ((mem_semimetricBall_ofReal hr).mpr hxp') ((mem_semimetricBall_ofReal hr).mpr hyp')
  constructor
  · intro htend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hle_right r hr
  · intro htend
    have h2 : Tendsto (fun r : ℝ ↦
        ⨆ p : X, semimetricEDiam d (semimetricBall d p (ENNReal.ofReal (2 * r))))
        (𝓝[>] 0) (𝓝 0) := by
      have hmul : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_const.mul continuous_id).continuousAt.mono_left
            nhdsWithin_le_nhds |>.trans_eq (by simp)) ?_
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        exact mul_pos zero_lt_two hr
      exact htend.comp hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have h := hle_left (2 * r) (mul_pos zero_lt_two hr)
    simpa [mul_div_cancel_left₀ r two_ne_zero] using h

/-- Limit uniqueness (Lemma 1): in a regular semimetric space, convergent sequences
have unique limits. -/
theorem IsRegularSemimetric.tendsto_unique {d : X → X → ℝ} (hd : IsRegularSemimetric d)
    {u : ℕ → X} {p q : X} (hp : Tendsto (fun n ↦ d (u n) p) atTop (𝓝 0))
    (hq : Tendsto (fun n ↦ d (u n) q) atTop (𝓝 0)) : p = q := by
  let _ : TopologicalSpace X := semimetricTopology d
  have _ : T2Space X := t2Space_semimetricTopology hd
  have hp' : Tendsto u atTop (𝓝 p) := (tendsto_semimetricTopology_iff hd).mpr (by
    simpa only [hd.isSemimetric.comm p] using hp)
  have hq' : Tendsto u atTop (𝓝 q) := (tendsto_semimetricTopology_iff hd).mpr (by
    simpa only [hd.isSemimetric.comm q] using hq)
  exact tendsto_nhds_unique hp' hq'

/-- Cauchy property of convergent sequences (Lemma 1): in a regular semimetric space,
every convergent sequence is Cauchy. -/
theorem IsRegularSemimetric.isSemimetricCauchy_of_tendsto {d : X → X → ℝ}
    (hd : IsRegularSemimetric d) {u : ℕ → X} {p : X}
    (hp : Tendsto (fun n ↦ d (u n) p) atTop (𝓝 0)) : IsSemimetricCauchy d u := by
  have hp' : Tendsto u atTop (@nhds X (semimetricTopology d) p) :=
    (tendsto_semimetricTopology_iff hd).mpr (by simpa only [hd.isSemimetric.comm p] using hp)
  exact isSemimetricCauchy_of_tendsto_semimetricTopology hd hp'

end BallsAndDiameters

/-! ### Topological properties, Lipschitz maps, and Hausdorff's theorem -/

section TopologyAndHausdorff

variable {X Y : Type*}

/-- Sequential closedness (Lemma 2): in any semimetric space, if $A$ is closed in
`Metric.semimetricTopology d` and $(x_n)$ is a sequence in $A$ converging to $p$, then $p \in A$.
-/
theorem IsSemimetric.mem_of_isClosed_semimetricTopology_of_tendsto {d : X → X → ℝ}
    (hd : IsSemimetric d) {A : Set X} (hA : @IsClosed X (semimetricTopology d) A)
    {u : ℕ → X} (hu : ∀ n, u n ∈ A) {p : X}
    (htend : Tendsto (fun n ↦ d (u n) p) atTop (𝓝 0)) : p ∈ A := by
  by_contra hpA
  have hopen : @IsOpen X (semimetricTopology d) Aᶜ :=
    @IsClosed.isOpen_compl X (semimetricTopology d) A hA
  rw [isOpen_semimetricTopology_iff] at hopen
  obtain ⟨r, hr, hsub⟩ := hopen p hpA
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) r hr
  have hdist := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg (u N) p), hd.comm] at hdist
  exact hsub hdist (hu N)

/-- Interior ball containment (Lemma 2): in a regular semimetric space, for every
$\varepsilon > 0$ there exists $r > 0$ such that
$\mathscr{B}(x, r) \subseteq \mathscr{B}(x, \varepsilon)^\circ$ for all $x \in X$. -/
theorem IsRegularSemimetric.semimetricBall_subset_interior {d : X → X → ℝ}
    (hd : IsRegularSemimetric d) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x : X,
      semimetricBall d x (ENNReal.ofReal r) ⊆
        @interior X (semimetricTopology d) (semimetricBall d x (ENNReal.ofReal ε)) := by
  obtain ⟨r, hr, htri⟩ := hd.exists_lt hε
  refine ⟨r, hr, fun x y hy ↦ ?_⟩
  let _ : TopologicalSpace X := semimetricTopology d
  rw [mem_interior_iff_mem_nhds, mem_nhds_semimetricTopology_iff hd]
  refine ⟨r, hr, fun z hz ↦ ?_⟩
  rw [mem_semimetricBall_ofReal hε]
  rw [mem_semimetricBall_ofReal hr] at hy
  exact htri z y x (by rw [hd.isSemimetric.comm]; exact hz) hy

/-- Hausdorff separation (Lemma 2): the semimetric topology of every regular semimetric
space is Hausdorff (`T2Space`). -/
theorem IsRegularSemimetric.t2Space_semimetricTopology {d : X → X → ℝ}
    (hd : IsRegularSemimetric d) : @T2Space X (semimetricTopology d) :=
  Metric.t2Space_semimetricTopology hd

/-- A map $T : X \to Y$ between semimetric spaces $(X, d)$ and $(Y, \rho)$ is *Lipschitzian* if
there exists $L \ge 0$ such that $\rho(T x, T y) \le L \cdot d(x, y)$ for all $x, y \in X$. -/
def IsSemimetricLipschitz (d : X → X → ℝ) (ρ : Y → Y → ℝ) (T : X → Y) : Prop :=
  ∃ L ≥ 0, ∀ x y : X, ρ (T x) (T y) ≤ L * d x y

/-- Equational unfolding of `Papers.arxiv_2111_15553.IsSemimetricLipschitz`. -/
theorem isSemimetricLipschitz_def (d : X → X → ℝ) (ρ : Y → Y → ℝ) (T : X → Y) :
    IsSemimetricLipschitz d ρ T = (∃ L ≥ 0, ∀ x y : X, ρ (T x) (T y) ≤ L * d x y) := rfl

/-- Logical characterization of `Papers.arxiv_2111_15553.IsSemimetricLipschitz`. -/
@[simp, grind =]
theorem isSemimetricLipschitz_iff {d : X → X → ℝ} {ρ : Y → Y → ℝ} {T : X → Y} :
    IsSemimetricLipschitz d ρ T ↔ ∃ L ≥ 0, ∀ x y : X, ρ (T x) (T y) ≤ L * d x y := Iff.rfl

/-- Continuity of Lipschitzian maps (Lemma 3): every Lipschitzian mapping between
semimetric spaces is continuous with respect to the semimetric topologies. -/
theorem IsSemimetricLipschitz.continuous {d : X → X → ℝ} {ρ : Y → Y → ℝ} {T : X → Y}
    (hT : IsSemimetricLipschitz d ρ T) :
    @Continuous X Y (semimetricTopology d) (semimetricTopology ρ) T := by
  let _ : TopologicalSpace X := semimetricTopology d
  let _ : TopologicalSpace Y := semimetricTopology ρ
  obtain ⟨L, hL0, hLip⟩ := hT
  rw [continuous_def]
  intro U hU
  rw [isOpen_semimetricTopology_iff] at hU ⊢
  intro p hp
  obtain ⟨r, hr, hsub⟩ := hU (T p) hp
  rcases eq_or_lt_of_le hL0 with rfl | hLpos
  · refine ⟨1, zero_lt_one, fun x _ ↦ hsub ?_⟩
    have h0 : ρ (T p) (T x) ≤ 0 := by simpa using hLip p x
    exact h0.trans_lt hr
  · refine ⟨r / L, div_pos hr hLpos, fun x hx ↦ hsub ?_⟩
    have hx' : d p x < r / L := hx
    change ρ (T p) (T x) < r
    exact (hLip p x).trans_lt ((lt_div_iff₀' hLpos).mp hx')

/-- A subset $H \subseteq X$ of a semimetric space $(X, d)$ is *totally bounded* if for every
$\varepsilon > 0$ there exists a finite subset $P \subseteq X$ such that
$H \subseteq \bigcup_{p \in P} \mathscr{B}(p, \varepsilon)$. -/
def IsSemimetricTotallyBounded (d : X → X → ℝ) (H : Set X) : Prop :=
  ∀ ε > 0, ∃ P : Finset X, H ⊆ ⋃ p ∈ P, semimetricBall d p (ENNReal.ofReal ε)

/-- Equational unfolding of `Papers.arxiv_2111_15553.IsSemimetricTotallyBounded`. -/
theorem isSemimetricTotallyBounded_def (d : X → X → ℝ) (H : Set X) :
    IsSemimetricTotallyBounded d H =
      (∀ ε > 0, ∃ P : Finset X, H ⊆ ⋃ p ∈ P, semimetricBall d p (ENNReal.ofReal ε)) := rfl

/-- Logical characterization of `Papers.arxiv_2111_15553.IsSemimetricTotallyBounded`. -/
@[simp, grind =]
theorem isSemimetricTotallyBounded_iff {d : X → X → ℝ} {H : Set X} :
    IsSemimetricTotallyBounded d H ↔
      ∀ ε > 0, ∃ P : Finset X, H ⊆ ⋃ p ∈ P, semimetricBall d p (ENNReal.ofReal ε) := Iff.rfl

/-- Subset monotonicity for `Papers.arxiv_2111_15553.IsSemimetricTotallyBounded`. -/
theorem IsSemimetricTotallyBounded.subset {d : X → X → ℝ} {A B : Set X}
    (hB : IsSemimetricTotallyBounded d B) (hAB : A ⊆ B) : IsSemimetricTotallyBounded d A :=
  fun ε hε ↦ let ⟨P, hP⟩ := hB ε hε; ⟨P, hAB.trans hP⟩

/-- If $(X, d)$ admits a real-valued triangle function $\Phi : \mathbb{R}_+^2 \to \mathbb{R}_+$,
then every totally bounded subset of $X$ is bounded. -/
theorem IsSemimetricTotallyBounded.isSemimetricBounded {d : X → X → ℝ} (hd : IsSemimetric d)
    {Φ : ℝ → ℝ → ℝ} (hΦ : IsRealTriangleFunction d Φ) {H : Set X}
    (hH : IsSemimetricTotallyBounded d H) : IsSemimetricBounded d H := by
  by_cases hHem : H = ∅
  · rw [hHem]
    simp [IsSemimetricBounded, semimetricEDiam_empty]
  · obtain ⟨P, hP⟩ := hH 1 zero_lt_one
    have hPne : P.Nonempty := by
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hHem
      obtain ⟨p, hpP, _⟩ := Set.mem_iUnion₂.mp (hP hx)
      exact ⟨p, hpP⟩
    let M₀ : ℝ := P.sup' hPne fun p ↦ P.sup' hPne fun q ↦ d p q
    have hM₀_nonneg : 0 ≤ M₀ := by
      have ⟨p₀, hp₀⟩ := hPne
      have h0 := Finset.le_sup' (fun q ↦ d p₀ q) hp₀
      have h1 := Finset.le_sup' (fun p ↦ P.sup' hPne fun q ↦ d p q) hp₀
      exact (hd.nonneg p₀ p₀).trans (h0.trans h1)
    let M : ℝ := Φ 1 (Φ M₀ 1)
    refine (isSemimetricBounded_iff_exists (d := d)).mpr ⟨M, hΦ.nonneg zero_le_one
      (hΦ.nonneg hM₀_nonneg zero_le_one), fun x hx y hy ↦ ?_⟩
    obtain ⟨p, hpP, hxp'⟩ := Set.mem_iUnion₂.mp (hP hx)
    obtain ⟨q, hqP, hyq'⟩ := Set.mem_iUnion₂.mp (hP hy)
    rw [mem_semimetricBall_ofReal zero_lt_one] at hxp' hyq'
    have hdpq : d p q ≤ M₀ :=
      (Finset.le_sup' (fun q' ↦ d p q') hqP).trans
        (Finset.le_sup' (fun p' ↦ P.sup' hPne fun q' ↦ d p' q') hpP)
    calc d x y ≤ Φ (d x p) (d p y) := hΦ.triangle x y p
      _ ≤ Φ (d x p) (Φ (d p q) (d q y)) :=
        hΦ.mono (hd.nonneg x p) (hd.nonneg p y) le_rfl (hΦ.triangle p y q)
      _ ≤ Φ 1 (Φ M₀ 1) := by
        refine hΦ.mono (hd.nonneg x p) (hΦ.nonneg (hd.nonneg p q) (hd.nonneg q y)) hxp'.le ?_
        refine hΦ.mono (hd.nonneg p q) (hd.nonneg q y) hdpq ?_
        rw [hd.comm q y]
        exact hyq'.le

/-- The family $\mathscr{T}(X)$ of nonempty closed and totally bounded subsets of $(X, d)$. -/
@[ext]
structure SemimetricTotallyBoundedSets {X : Type*} (d : X → X → ℝ) where
  /-- Underlying subset of $X$. -/
  carrier : Set X
  /-- Nonemptiness of `carrier`. -/
  nonempty' : carrier.Nonempty
  /-- Closedness in `Metric.semimetricTopology d`. -/
  isClosed' : @IsClosed X (semimetricTopology d) carrier
  /-- Total boundedness with respect to $d$. -/
  isTotallyBounded' : IsSemimetricTotallyBounded d carrier

namespace SemimetricTotallyBoundedSets

instance instSetLike (d : X → X → ℝ) : SetLike (SemimetricTotallyBoundedSets d) X where
  coe := carrier
  coe_injective A B h := by cases A; cases B; congr

@[simp, norm_cast]
lemma coe_mk (d : X → X → ℝ) (A : Set X) (hne : A.Nonempty)
    (hcl : @IsClosed X (semimetricTopology d) A) (htb : IsSemimetricTotallyBounded d A) :
    ((mk A hne hcl htb : SemimetricTotallyBoundedSets d) : Set X) = A := rfl

@[simp, grind =]
lemma carrier_eq_coe (d : X → X → ℝ) (A : SemimetricTotallyBoundedSets d) :
    A.carrier = (A : Set X) := rfl

lemma nonempty {d : X → X → ℝ} (A : SemimetricTotallyBoundedSets d) : (A : Set X).Nonempty :=
  A.nonempty'

lemma isClosed {d : X → X → ℝ} (A : SemimetricTotallyBoundedSets d) :
    @IsClosed X (semimetricTopology d) (A : Set X) := A.isClosed'

lemma isTotallyBounded {d : X → X → ℝ} (A : SemimetricTotallyBoundedSets d) :
    IsSemimetricTotallyBounded d (A : Set X) := A.isTotallyBounded'

/-- Singleton member $\{x\} \in \mathscr{T}(X)$ in a regular semimetric space. -/
def singleton {d : X → X → ℝ} (hd : IsRegularSemimetric d) (x : X) :
    SemimetricTotallyBoundedSets d where
  carrier := {x}
  nonempty' := Set.singleton_nonempty x
  isClosed' := by
    let _ : TopologicalSpace X := semimetricTopology d
    have _ : T2Space X := t2Space_semimetricTopology hd
    exact isClosed_singleton
  isTotallyBounded' ε hε := ⟨{x}, by
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    simp only [Set.mem_iUnion, Finset.mem_singleton, exists_prop]
    exact ⟨x, rfl,
      IsSemimetric.mem_semimetricBall_self hd.isSemimetric x (ENNReal.ofReal_pos.mpr hε)⟩⟩

@[simp]
lemma coe_singleton {d : X → X → ℝ} (hd : IsRegularSemimetric d) (x : X) :
    ((singleton hd x : SemimetricTotallyBoundedSets d) : Set X) = {x} := rfl

end SemimetricTotallyBoundedSets

/-- The family $\mathscr{K}(X)$ of nonempty compact subsets of $(X, d)$ with respect to
`Metric.semimetricTopology d`. -/
@[ext]
structure SemimetricCompacts {X : Type*} (d : X → X → ℝ) where
  /-- Underlying subset of $X$. -/
  carrier : Set X
  /-- Nonemptiness of `carrier`. -/
  nonempty' : carrier.Nonempty
  /-- Compactness in `Metric.semimetricTopology d`. -/
  isCompact' : @IsCompact X (semimetricTopology d) carrier

namespace SemimetricCompacts

instance instSetLike (d : X → X → ℝ) : SetLike (SemimetricCompacts d) X where
  coe := carrier
  coe_injective A B h := by cases A; cases B; congr

@[simp, norm_cast]
lemma coe_mk (d : X → X → ℝ) (A : Set X) (hne : A.Nonempty)
    (hcmp : @IsCompact X (semimetricTopology d) A) :
    ((mk A hne hcmp : SemimetricCompacts d) : Set X) = A := rfl

@[simp, grind =]
lemma carrier_eq_coe (d : X → X → ℝ) (A : SemimetricCompacts d) :
    A.carrier = (A : Set X) := rfl

lemma nonempty {d : X → X → ℝ} (A : SemimetricCompacts d) : (A : Set X).Nonempty :=
  A.nonempty'

lemma isCompact {d : X → X → ℝ} (A : SemimetricCompacts d) :
    @IsCompact X (semimetricTopology d) (A : Set X) := A.isCompact'

/-- Singleton member $\{x\} \in \mathscr{K}(X)$. -/
def singleton (d : X → X → ℝ) (x : X) : SemimetricCompacts d where
  carrier := {x}
  nonempty' := Set.singleton_nonempty x
  isCompact' := @isCompact_singleton X (semimetricTopology d) x

@[simp]
lemma coe_singleton (d : X → X → ℝ) (x : X) :
    ((singleton d x : SemimetricCompacts d) : Set X) = {x} := rfl

instance instNonempty [Nonempty X] (d : X → X → ℝ) : Nonempty (SemimetricCompacts d) :=
  ⟨singleton d (Classical.arbitrary X)⟩

end SemimetricCompacts

private lemma isSemimetricTotallyBounded_iff_metric {d : X → X → ℝ} (hd : IsRegularSemimetric d)
    {H : Set X} :
    IsSemimetricTotallyBounded d H ↔
      @TotallyBounded X hd.toMetricSpace.toUniformSpace H := by
  let _ : MetricSpace X := hd.toMetricSpace
  have hequiv := areUniformlyEquiv_iff.mp hd.areUniformlyEquiv_toMetricSpace
  rw [Metric.totallyBounded_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hδ_imp⟩ := hequiv.1 ε hε
    obtain ⟨P, hP⟩ := h δ hδ
    refine ⟨(P : Set X), P.finite_toSet, fun x hx ↦ ?_⟩
    obtain ⟨p, hpP, hxp'⟩ := Set.mem_iUnion₂.mp (hP hx)
    rw [mem_semimetricBall_ofReal hδ] at hxp'
    refine Set.mem_iUnion₂.mpr ⟨p, hpP, ?_⟩
    rw [Metric.mem_ball]
    exact hδ_imp x p hxp'
  · intro h ε hε
    obtain ⟨δ, hδ, hδ_imp⟩ := hequiv.2 ε hε
    obtain ⟨P, hPfin, hP⟩ := h δ hδ
    refine ⟨hPfin.toFinset, fun x hx ↦ ?_⟩
    obtain ⟨p, hpP, hxp'⟩ := Set.mem_iUnion₂.mp (hP hx)
    refine Set.mem_iUnion₂.mpr ⟨p, hPfin.mem_toFinset.mpr hpP, ?_⟩
    rw [mem_semimetricBall_ofReal hε]
    rw [Metric.mem_ball] at hxp'
    exact hδ_imp x p hxp'

/-- **Hausdorff's Compactness Theorem (Theorem 4)**: in a complete regular semimetric space
$(X, d)$, a subset $H \subseteq X$ is compact (with respect to `Metric.semimetricTopology d`) if
and only if it is closed and totally bounded. -/
theorem IsRegularSemimetric.isCompact_semimetricTopology_iff {d : X → X → ℝ}
    (hd : IsRegularSemimetric d) (hcomp : IsSemimetricComplete d) {H : Set X} :
    @IsCompact X (semimetricTopology d) H ↔
      @IsClosed X (semimetricTopology d) H ∧ IsSemimetricTotallyBounded d H := by
  let _ : MetricSpace X := hd.toMetricSpace
  have _ : CompleteSpace X :=
    completeSpace_of_isSemimetricComplete hcomp hd.areUniformlyEquiv_toMetricSpace
  have htop : hd.toMetricSpace.toUniformSpace.toTopologicalSpace = semimetricTopology d :=
    hd.toTopologicalSpace_toMetricSpace
  rw [← htop, isCompact_iff_totallyBounded_isComplete, isSemimetricTotallyBounded_iff_metric hd,
    and_comm]
  exact and_congr_left fun _ ↦ ⟨fun h ↦ h.isClosed, fun h ↦ h.isComplete⟩

/-- In a complete regular semimetric space, $\mathscr{K}(X)$ and $\mathscr{T}(X)$ are canonically
equivalent. -/
def SemimetricCompacts.equivTotallyBoundedSets {d : X → X → ℝ} (hd : IsRegularSemimetric d)
    (hcomp : IsSemimetricComplete d) :
    SemimetricCompacts d ≃ SemimetricTotallyBoundedSets d where
  toFun K :=
    let h := (IsRegularSemimetric.isCompact_semimetricTopology_iff hd hcomp).mp K.isCompact
    ⟨K, K.nonempty, h.1, h.2⟩
  invFun T :=
    ⟨T, T.nonempty,
      (IsRegularSemimetric.isCompact_semimetricTopology_iff hd hcomp).mpr
        ⟨T.isClosed, T.isTotallyBounded⟩⟩
  left_inv K := by ext; rfl
  right_inv T := by ext; rfl

@[simp]
lemma SemimetricCompacts.coe_equivTotallyBoundedSets {d : X → X → ℝ}
    (hd : IsRegularSemimetric d) (hcomp : IsSemimetricComplete d) (K : SemimetricCompacts d) :
    ((equivTotallyBoundedSets hd hcomp K : SemimetricTotallyBoundedSets d) : Set X) = K := rfl

@[simp]
lemma SemimetricCompacts.coe_equivTotallyBoundedSets_symm {d : X → X → ℝ}
    (hd : IsRegularSemimetric d) (hcomp : IsSemimetricComplete d)
    (T : SemimetricTotallyBoundedSets d) :
    (((equivTotallyBoundedSets hd hcomp).symm T : SemimetricCompacts d) : Set X) = T := rfl

end TopologyAndHausdorff

end Papers.arxiv_2111_15553
