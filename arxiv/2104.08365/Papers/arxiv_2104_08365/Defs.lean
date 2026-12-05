/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Armstrong-Goodall, R. S. MacKay,
   "Dobrushin and Steif metrics are equal", arXiv:2104.08365, https://arxiv.org/abs/2104.08365.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Dobrushin and Steif Distances on Countable Products of Metric Spaces

Definitions and foundational reductions for the Dobrushin distance $D(\mu, \nu)$ and the Steif
distance $\bar{d}(\mu, \nu)$ on Borel probability measures over a product space
$X = \prod_{s \in S} X_s$ of metric spaces of uniformly bounded diameter.

## Main declarations

* `Papers.«arxiv-2104.08365».iSup_ediam_univ_lt_top_iff`: equivalence between
  $(\sup_{s \in S} \mathrm{diam}(X_s)) < \infty$ (`Metric.ediam` in `ℝ≥0∞`) and existence of a
  uniform `ℝ≥0` upper bound on all site distances.
* `Papers.«arxiv-2104.08365».coordDist`: the single-site coordinate semi-metric
  $d_s(x, y) = d_s(x_s, y_s)$ on $X \times X$, together with continuity, semi-metric axioms,
  uniform boundedness, and integrability against finite Borel measures.
* `Papers.«arxiv-2104.08365».partialLipschitz`, `Papers.«arxiv-2104.08365».dobrushinSeminorm`,
  `Papers.«arxiv-2104.08365».dobrushinSmooth`, `Papers.«arxiv-2104.08365».constFunctions`: the
  single-site partial Lipschitz constant $\Delta_s(f) \in [0, \infty]$, Dobrushin semi-norm
  $\|f\| = \sum_{s \in S} \Delta_s(f) \in [0, \infty]$, continuous Dobrushin smooth functions
  $\mathcal{F}$, and constant functions $\mathcal{C}$.
* `Papers.«arxiv-2104.08365».dobrushinDist`, `Papers.«arxiv-2104.08365».steifDist`: the Dobrushin
  distance $D(\mu, \nu)$ and the Steif optimal-coupling distance $\bar{d}(\mu, \nu)$ on
  `MeasureTheory.ProbabilityMeasure (∀ s, X s)`.
* `Papers.«arxiv-2104.08365».dobrushinSimplex`, `Papers.«arxiv-2104.08365».weightedCoordCost`,
  `Papers.«arxiv-2104.08365».weightedLipschitzSet`: the sub-probability weight set $E$, weighted
  coordinate semi-metric $c_e(x, y) = \sum_{s \in S} e_s d_s(x, y)$, and $1$-Lipschitz function
  class $F_e$.
* `Papers.«arxiv-2104.08365».sub_le_weightedCoordCost_toReal_partialLipschitz`,
  `Papers.«arxiv-2104.08365».dobrushinSmooth_unitBall_eq_biUnion`,
  `Papers.«arxiv-2104.08365».dobrushinDist_eq_sSup_unitBall`,
  `Papers.«arxiv-2104.08365».dobrushinDist_eq_sSup_weightedLipschitzSet`: sequential
  coordinate-replacement bound, unit-ball decomposition $\{f \in \mathcal{F} : \|f\| \le 1\} =
  \bigcup_{e \in E} F_e$, degree-one homogeneity reduction, and the iterated supremum identity for
  $D(\mu, \nu)$.

## Source correspondence

* `main.tex`:
  - Section 2, lines 52–54 (uniform diameter bound and coordinate semi-metric $d_s$):
    `iSup_ediam_univ_lt_top_iff`, `coordDist`, `continuous_coordDist`, `coordDist_nonneg`,
    `coordDist_symm`, `coordDist_self`, `coordDist_triangle`, `coordDist_le_toReal_iSup_ediam`,
    `integrable_coordDist`.
  - Section 2, lines 56–57 ($\Delta_s(f)$, $\|f\|$, $\mathcal{F}$, $\mathcal{C}$):
    `partialLipschitz`, `sub_le_toReal_partialLipschitz_mul_dist`, `dobrushinSeminorm`,
    `dobrushinSmooth`, `constFunctions`.
  - Section 2, lines 60–71 (Dobrushin distance $D(\mu, \nu)$ and Steif distance
    $\bar{d}(\mu, \nu)$):
    `dobrushinDist`, `dobrushinDist_self`, `dobrushinDist_comm`, `dobrushinDist_nonneg`,
    `steifDist`, `steifDist_self`, `steifDist_comm`, `steifDist_nonneg`, `isGLB_steifDist`.
  - Section 3 (`\label{sec:proof}`), lines 82–94 and `\label{eq:D2}`:
    `dobrushinSimplex`, `weightedCoordCost`, `weightedLipschitzSet`,
    `sub_le_weightedCoordCost_toReal_partialLipschitz`,
    `mem_constFunctions_iff_dobrushinSeminorm_eq_zero`,
    `dobrushinSmooth_unitBall_eq_biUnion`, `dobrushinDist_eq_sSup_unitBall`,
    `dobrushinDist_eq_sSup_weightedLipschitzSet`.

## Formalization notes

* Line 57 of `main.tex` defines $\mathcal{F}$ purely by
  $\|f\| < \infty$ without requiring continuity in the product topology (which was present in
  MacKay [M1, 2011]). On infinite products such as $\{0, 1\}^{\mathbb{N}}$, non-constant tail
  functions invariant under single-site modifications satisfy $\Delta_s(f) = 0$ for every $s$,
  refuting $\{f : \|f\| \le 1\} \subseteq \bigcup_{e \in E} F_e$ on lines 86–88 because every
  $f \in F_e$ ($e \in E$) is continuous in the product topology. Requiring `Continuous f` in
  `dobrushinSmooth` restores the exact identity
  `{f ∈ dobrushinSmooth | dobrushinSeminorm f ≤ 1} = ⋃ e ∈ dobrushinSimplex S,
  weightedLipschitzSet e` (see `Counterexamples.lean` and `README.md#formalization-notes`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2104_08365

/-! ### Uniform diameter bound and coordinate semi-metric -/

section CoordDist

/-- The extended supremum of site diameters $\sup_{s \in S} \mathrm{diam}(X_s)$ is finite if and
only if all site distances are uniformly bounded by a single nonnegative constant
$D \in \mathbb{R}_{\ge 0}$. -/
theorem iSup_ediam_univ_lt_top_iff {S : Type*} {X : S → Type*} [∀ s, PseudoMetricSpace (X s)] :
    (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤ ↔
      ∃ D : ℝ≥0, ∀ (s : S) (x y : X s), dist x y ≤ D := by
  constructor
  · intro h
    refine ⟨(⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toNNReal, fun s x y ↦ ?_⟩
    have hed : edist x y ≤ ⨆ t : S, Metric.ediam (Set.univ : Set (X t)) :=
      (Metric.edist_le_ediam_of_mem (mem_univ x) (mem_univ y)).trans
        (le_iSup (fun t : S ↦ Metric.ediam (Set.univ : Set (X t))) s)
    rw [edist_nndist, ← ENNReal.coe_toNNReal h.ne, ENNReal.coe_le_coe] at hed
    exact hed
  · rintro ⟨D, hD⟩
    refine lt_of_le_of_lt (b := (D : ℝ≥0∞))
      (iSup_le fun s ↦ Metric.ediam_le fun x _ y _ ↦ ?_) ENNReal.coe_lt_top
    rw [edist_nndist, ENNReal.coe_le_coe]
    exact hD s x y

/-- Coordinate semi-metric $d_s(z_1, z_2) = d_s((z_1)_s, (z_2)_s)$ on the product space
$\prod_{t \in S} X_t$. -/
def coordDist {S : Type*} (X : S → Type*) [∀ s, PseudoMetricSpace (X s)] (s : S)
    (z : (∀ t, X t) × (∀ t, X t)) : ℝ :=
  dist (z.1 s) (z.2 s)

/-- Definitional unfolding of `coordDist`. -/
theorem coordDist_def {S : Type*} (X : S → Type*) [∀ s, PseudoMetricSpace (X s)] (s : S)
    (z : (∀ t, X t) × (∀ t, X t)) : coordDist X s z = dist (z.1 s) (z.2 s) := by rfl

@[simp, grind =]
theorem coordDist_apply {S : Type*} (X : S → Type*) [∀ s, PseudoMetricSpace (X s)] (s : S)
    (z : (∀ t, X t) × (∀ t, X t)) : coordDist X s z = dist (z.1 s) (z.2 s) := by rfl

/-- The coordinate semi-metric $d_s$ is continuous with respect to the product topology. -/
theorem continuous_coordDist {S : Type*} (X : S → Type*) [∀ s, PseudoMetricSpace (X s)] (s : S) :
    Continuous (coordDist X s) := by
  unfold coordDist
  exact Continuous.dist ((continuous_apply s).comp continuous_fst)
    ((continuous_apply s).comp continuous_snd)

/-- The coordinate semi-metric $d_s$ is nonnegative everywhere. -/
theorem coordDist_nonneg {S : Type*} (X : S → Type*) [∀ s, PseudoMetricSpace (X s)] (s : S)
    (z : (∀ t, X t) × (∀ t, X t)) : 0 ≤ coordDist X s z :=
  dist_nonneg

/-- The coordinate semi-metric $d_s$ is symmetric in its two product-space arguments. -/
theorem coordDist_symm {S : Type*} (X : S → Type*) [∀ s, PseudoMetricSpace (X s)] (s : S)
    (x y : ∀ t, X t) : coordDist X s (x, y) = coordDist X s (y, x) :=
  dist_comm (x s) (y s)

/-- The coordinate semi-metric $d_s$ is invariant under `Prod.swap`. -/
theorem coordDist_swap {S : Type*} (X : S → Type*) [∀ s, PseudoMetricSpace (X s)] (s : S)
    (z : (∀ t, X t) × (∀ t, X t)) : coordDist X s z.swap = coordDist X s z :=
  dist_comm (z.2 s) (z.1 s)

/-- The coordinate semi-metric $d_s$ vanishes on the diagonal. -/
theorem coordDist_self {S : Type*} (X : S → Type*) [∀ s, PseudoMetricSpace (X s)] (s : S)
    (x : ∀ t, X t) : coordDist X s (x, x) = 0 :=
  dist_self (x s)

/-- Triangle inequality for the coordinate semi-metric $d_s$. -/
theorem coordDist_triangle {S : Type*} (X : S → Type*) [∀ s, PseudoMetricSpace (X s)] (s : S)
    (x y z : ∀ t, X t) : coordDist X s (x, z) ≤ coordDist X s (x, y) + coordDist X s (y, z) :=
  dist_triangle (x s) (y s) (z s)

/-- Under a finite supremum of site diameters, every coordinate distance $d_s(z)$ is bounded above
by the real value of $\sup_{t \in S} \mathrm{diam}(X_t)$. -/
theorem coordDist_le_toReal_iSup_ediam {S : Type*} {X : S → Type*} [∀ s, PseudoMetricSpace (X s)]
    (hdiam : (⨆ t : S, Metric.ediam (Set.univ : Set (X t))) < ⊤) (s : S)
    (z : (∀ t, X t) × (∀ t, X t)) :
    coordDist X s z ≤ (⨆ t : S, Metric.ediam (Set.univ : Set (X t))).toReal := by
  have hed : ENNReal.ofReal (dist (z.1 s) (z.2 s)) ≤
      ⨆ t : S, Metric.ediam (Set.univ : Set (X t)) := by
    rw [← edist_dist]
    exact (Metric.edist_le_ediam_of_mem (mem_univ _) (mem_univ _)).trans
      (le_iSup (fun t : S ↦ Metric.ediam (Set.univ : Set (X t))) s)
  exact (ENNReal.ofReal_le_iff_le_toReal hdiam.ne).mp hed

/-- Under a finite supremum of site diameters, the range of `coordDist X s` is bounded above. -/
theorem bddAbove_range_coordDist {S : Type*} {X : S → Type*} [∀ s, PseudoMetricSpace (X s)]
    (hdiam : (⨆ t : S, Metric.ediam (Set.univ : Set (X t))) < ⊤) (s : S) :
    BddAbove (Set.range (coordDist X s)) :=
  ⟨(⨆ t : S, Metric.ediam (Set.univ : Set (X t))).toReal, by
    rintro _ ⟨z, rfl⟩; exact coordDist_le_toReal_iSup_ediam hdiam s z⟩

end CoordDist

section CoordDistMeasure

variable {S : Type*} {X : S → Type*} [∀ s, PseudoMetricSpace (X s)]
  [∀ s, SecondCountableTopology (X s)] [∀ s, MeasurableSpace (X s)] [∀ s, BorelSpace (X s)]

/-- On a product of second-countable Borel pseudo-metric spaces, each coordinate semi-metric
`coordDist X s` is measurable on the product measurable space. -/
theorem measurable_coordDist (X : S → Type*) [∀ s, PseudoMetricSpace (X s)]
    [∀ s, SecondCountableTopology (X s)] [∀ s, MeasurableSpace (X s)] [∀ s, BorelSpace (X s)]
    (s : S) : Measurable (coordDist X s) := by
  unfold coordDist
  exact continuous_dist.measurable.comp (((measurable_pi_apply s).comp measurable_fst).prodMk
    ((measurable_pi_apply s).comp measurable_snd))

/-- Under uniformly bounded site diameters, `coordDist X s` is Bochner integrable with respect to
every finite measure on the product space. -/
theorem integrable_coordDist (hdiam : (⨆ t : S, Metric.ediam (Set.univ : Set (X t))) < ⊤) (s : S)
    (m : Measure ((∀ t, X t) × (∀ t, X t))) [IsFiniteMeasure m] :
    Integrable (coordDist X s) m := by
  refine Integrable.of_bound (measurable_coordDist X s).aestronglyMeasurable
    (⨆ t : S, Metric.ediam (Set.univ : Set (X t))).toReal (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (coordDist_nonneg X s z)]
  exact coordDist_le_toReal_iSup_ediam hdiam s z

/-- Against any probability measure on $X \times X$, the integral of `coordDist X s` is at most
the uniform site-diameter bound. -/
theorem integral_coordDist_le_toReal_iSup_ediam
    (hdiam : (⨆ t : S, Metric.ediam (Set.univ : Set (X t))) < ⊤) (s : S)
    (m : Measure ((∀ t, X t) × (∀ t, X t))) [IsProbabilityMeasure m] :
    ∫ z, coordDist X s z ∂m ≤ (⨆ t : S, Metric.ediam (Set.univ : Set (X t))).toReal := by
  calc
    ∫ z, coordDist X s z ∂m ≤
        ∫ _, (⨆ t : S, Metric.ediam (Set.univ : Set (X t))).toReal ∂m :=
      integral_mono (integrable_coordDist hdiam s m) (integrable_const _)
        (coordDist_le_toReal_iSup_ediam hdiam s)
    _ = (⨆ t : S, Metric.ediam (Set.univ : Set (X t))).toReal := by simp

/-- Under uniformly bounded site diameters, the family of site integrals $\int d_s \, dm$ is
bounded above for every probability measure $m$ on $X \times X$. -/
theorem bddAbove_range_integral_coordDist
    (hdiam : (⨆ t : S, Metric.ediam (Set.univ : Set (X t))) < ⊤)
    (m : Measure ((∀ t, X t) × (∀ t, X t))) [IsProbabilityMeasure m] :
    BddAbove (Set.range fun s : S ↦ ∫ z, coordDist X s z ∂m) :=
  ⟨(⨆ t : S, Metric.ediam (Set.univ : Set (X t))).toReal, by
    rintro _ ⟨s, rfl⟩; exact integral_coordDist_le_toReal_iSup_ediam hdiam s m⟩

end CoordDistMeasure

/-! ### Partial Lipschitz constants, Dobrushin semi-norm, and smooth functions -/

section DobrushinSeminorm

variable {S : Type*} {X : S → Type*} [∀ s, PseudoMetricSpace (X s)]

/-- Single-site partial Lipschitz constant
$\Delta_s(f) = \sup \{ (f(x) - f(y)) / d_s(x_s, y_s) : x \ne y,\; \forall t \ne s,\, x_t = y_t \}$
valued in $[0, \infty]$. -/
noncomputable def partialLipschitz (s : S) (f : (∀ t, X t) → ℝ) : ℝ≥0∞ :=
  ⨆ (x : ∀ t, X t) (y : ∀ t, X t) (_ : x ≠ y) (_ : ∀ t ≠ s, x t = y t),
    ENNReal.ofReal ((f x - f y) / dist (x s) (y s))

/-- Definitional unfolding of `partialLipschitz`. -/
theorem partialLipschitz_def (s : S) (f : (∀ t, X t) → ℝ) :
    partialLipschitz s f =
      ⨆ (x : ∀ t, X t) (y : ∀ t, X t) (_ : x ≠ y) (_ : ∀ t ≠ s, x t = y t),
        ENNReal.ofReal ((f x - f y) / dist (x s) (y s)) := by rfl

/-- Upper-bound characterization of `partialLipschitz s f ≤ c` over distinct configurations
agreeing outside site `s`. -/
theorem partialLipschitz_le_iff {s : S} {f : (∀ t, X t) → ℝ} {c : ℝ≥0∞} :
    partialLipschitz s f ≤ c ↔
      ∀ x y : ∀ t, X t, x ≠ y → (∀ t ≠ s, x t = y t) →
        ENNReal.ofReal ((f x - f y) / dist (x s) (y s)) ≤ c := by
  simp only [partialLipschitz_def, iSup_le_iff]

/-- The partial Lipschitz constant of a constant function is zero. -/
@[simp]
theorem partialLipschitz_const (s : S) (c : ℝ) :
    partialLipschitz (X := X) s (Function.const (∀ t, X t) c) = 0 := by
  simp [partialLipschitz_def]

/-- The partial Lipschitz constant of the zero function is zero. -/
@[simp]
theorem partialLipschitz_zero (s : S) : partialLipschitz (X := X) s 0 = 0 := by
  simp [partialLipschitz_def]

/-- Negating a function preserves its partial Lipschitz constant at every site. -/
@[simp]
theorem partialLipschitz_neg (s : S) (f : (∀ t, X t) → ℝ) :
    partialLipschitz s (-f) = partialLipschitz s f := by
  have hle (g : (∀ t, X t) → ℝ) : partialLipschitz s (-g) ≤ partialLipschitz s g := by
    rw [partialLipschitz_le_iff]
    intro x y hxy hts
    have heq : ((-g) x - (-g) y) / dist (x s) (y s) = (g y - g x) / dist (y s) (x s) := by
      rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, dist_comm]
    rw [heq]
    exact le_iSup₂_of_le y x (le_iSup₂_of_le hxy.symm (fun t ht ↦ (hts t ht).symm) le_rfl)
  exact le_antisymm (hle f) (by simpa only [neg_neg] using hle (-f))

/-- Scaling a function on the left by a nonnegative real scales `partialLipschitz` by
`ENNReal.ofReal a`. -/
theorem partialLipschitz_mul_left {a : ℝ} (ha : 0 ≤ a) (s : S) (f : (∀ t, X t) → ℝ) :
    partialLipschitz s (fun x ↦ a * f x) = ENNReal.ofReal a * partialLipschitz s f := by
  rw [partialLipschitz_def, partialLipschitz_def]
  simp_rw [ENNReal.mul_iSup]
  refine iSup_congr fun x ↦ iSup_congr fun y ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  rw [← mul_sub, mul_div_assoc, ENNReal.ofReal_mul ha]

/-- Subadditivity of `partialLipschitz` with respect to pointwise addition. -/
theorem partialLipschitz_add_le (s : S) (f g : (∀ t, X t) → ℝ) :
    partialLipschitz s (f + g) ≤ partialLipschitz s f + partialLipschitz s g := by
  rw [partialLipschitz_le_iff]
  intro x y hxy hts
  have hsplit : ((f + g) x - (f + g) y) / dist (x s) (y s) =
      (f x - f y) / dist (x s) (y s) + (g x - g y) / dist (x s) (y s) := by
    simp only [Pi.add_apply]; ring
  rw [hsplit]
  exact ENNReal.ofReal_add_le.trans (add_le_add
    (le_iSup₂_of_le x y (le_iSup₂_of_le hxy hts le_rfl))
    (le_iSup₂_of_le x y (le_iSup₂_of_le hxy hts le_rfl)))

/-- Dobrushin semi-norm $\|f\| = \sum_{s \in S} \Delta_s(f) \in [0, \infty]$. -/
noncomputable def dobrushinSeminorm (f : (∀ t, X t) → ℝ) : ℝ≥0∞ :=
  ∑' s : S, partialLipschitz s f

/-- Definitional unfolding of `dobrushinSeminorm`. -/
theorem dobrushinSeminorm_def (f : (∀ t, X t) → ℝ) :
    dobrushinSeminorm f = ∑' s : S, partialLipschitz s f := by rfl

/-- Every single-site partial Lipschitz constant is bounded above by `dobrushinSeminorm f`. -/
theorem partialLipschitz_le_dobrushinSeminorm (s : S) (f : (∀ t, X t) → ℝ) :
    partialLipschitz s f ≤ dobrushinSeminorm f := by
  rw [dobrushinSeminorm_def]; exact le_tsum (fun t ↦ partialLipschitz t f) s

/-- If `dobrushinSeminorm f < ⊤`, then every site's `partialLipschitz s f` is finite. -/
theorem partialLipschitz_ne_top_of_dobrushinSeminorm_lt_top {f : (∀ t, X t) → ℝ}
    (hf : dobrushinSeminorm f < ⊤) (s : S) : partialLipschitz s f ≠ ⊤ :=
  ((partialLipschitz_le_dobrushinSeminorm s f).trans_lt hf).ne

/-- If `dobrushinSeminorm f < ⊤`, the real-valued partial Lipschitz constants are summable. -/
theorem summable_toReal_partialLipschitz {f : (∀ t, X t) → ℝ}
    (hf : dobrushinSeminorm f < ⊤) : Summable fun s : S ↦ (partialLipschitz s f).toReal :=
  ENNReal.summable_toReal hf.ne

/-- If `dobrushinSeminorm f < ⊤`, the sum of real-valued partial Lipschitz constants equals
`(dobrushinSeminorm f).toReal`. -/
theorem tsum_toReal_partialLipschitz {f : (∀ t, X t) → ℝ} (hf : dobrushinSeminorm f < ⊤) :
    (∑' s : S, (partialLipschitz s f).toReal) = (dobrushinSeminorm f).toReal :=
  (ENNReal.tsum_toReal_eq (partialLipschitz_ne_top_of_dobrushinSeminorm_lt_top hf)).symm

/-- The Dobrushin semi-norm of a constant function is zero. -/
@[simp]
theorem dobrushinSeminorm_const (c : ℝ) :
    dobrushinSeminorm (X := X) (Function.const (∀ t, X t) c) = 0 := by simp [dobrushinSeminorm_def]

/-- The Dobrushin semi-norm of the zero function is zero. -/
@[simp]
theorem dobrushinSeminorm_zero : dobrushinSeminorm (X := X) 0 = 0 := by simp [dobrushinSeminorm_def]

/-- Negating a function preserves its Dobrushin semi-norm. -/
@[simp]
theorem dobrushinSeminorm_neg (f : (∀ t, X t) → ℝ) :
    dobrushinSeminorm (-f) = dobrushinSeminorm f := by simp [dobrushinSeminorm_def]

/-- Scaling a function on the left by a nonnegative real scales `dobrushinSeminorm` by
`ENNReal.ofReal a`. -/
theorem dobrushinSeminorm_mul_left {a : ℝ} (ha : 0 ≤ a) (f : (∀ t, X t) → ℝ) :
    dobrushinSeminorm (fun x ↦ a * f x) = ENNReal.ofReal a * dobrushinSeminorm f := by
  simp_rw [dobrushinSeminorm_def, partialLipschitz_mul_left ha, ENNReal.tsum_mul_left]

/-- Triangle inequality (subadditivity) of `dobrushinSeminorm`. -/
theorem dobrushinSeminorm_add_le (f g : (∀ t, X t) → ℝ) :
    dobrushinSeminorm (f + g) ≤ dobrushinSeminorm f + dobrushinSeminorm g := by
  rw [dobrushinSeminorm_def, dobrushinSeminorm_def, dobrushinSeminorm_def, ← tsum_add]
  exact tsum_le_tsum fun s ↦ partialLipschitz_add_le s f g

/-- Set $\mathcal{F}$ of Dobrushin smooth functions: real-valued functions on $\prod_{s \in S} X_s$
that are continuous for the product topology and have finite Dobrushin semi-norm. -/
def dobrushinSmooth : Set ((∀ s, X s) → ℝ) :=
  {f | Continuous f ∧ dobrushinSeminorm f < ⊤}

/-- Definitional unfolding of `dobrushinSmooth`. -/
theorem dobrushinSmooth_def :
    dobrushinSmooth (S := S) (X := X) = {f | Continuous f ∧ dobrushinSeminorm f < ⊤} := by rfl

@[simp, grind =]
theorem mem_dobrushinSmooth_iff {f : (∀ s, X s) → ℝ} :
    f ∈ dobrushinSmooth ↔ Continuous f ∧ dobrushinSeminorm f < ⊤ := by rfl

/-- Constant functions belong to `dobrushinSmooth`. -/
theorem const_mem_dobrushinSmooth (c : ℝ) : Function.const (∀ s, X s) c ∈ dobrushinSmooth :=
  ⟨continuous_const, by simp⟩

/-- The zero function belongs to `dobrushinSmooth`. -/
theorem zero_mem_dobrushinSmooth : (0 : (∀ s, X s) → ℝ) ∈ dobrushinSmooth :=
  ⟨continuous_const, by simp⟩

/-- `dobrushinSmooth` is closed under negation. -/
theorem neg_mem_dobrushinSmooth {f : (∀ s, X s) → ℝ} (hf : f ∈ dobrushinSmooth) :
    -f ∈ dobrushinSmooth :=
  ⟨hf.1.neg, by simpa using hf.2⟩

/-- `dobrushinSmooth` is closed under addition. -/
theorem add_mem_dobrushinSmooth {f g : (∀ s, X s) → ℝ}
    (hf : f ∈ dobrushinSmooth) (hg : g ∈ dobrushinSmooth) : f + g ∈ dobrushinSmooth :=
  ⟨hf.1.add hg.1, (dobrushinSeminorm_add_le f g).trans_lt (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩)⟩

/-- `dobrushinSmooth` is closed under nonnegative scalar multiplication. -/
theorem mul_left_mem_dobrushinSmooth {a : ℝ} (ha : 0 ≤ a) {f : (∀ s, X s) → ℝ}
    (hf : f ∈ dobrushinSmooth) : (fun x ↦ a * f x) ∈ dobrushinSmooth :=
  ⟨continuous_const.mul hf.1, by
    rw [dobrushinSeminorm_mul_left ha]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2⟩

end DobrushinSeminorm

section ConstFunctions

/-- Set $\mathcal{C}$ of constant real-valued functions on $\alpha$. -/
def constFunctions (α : Type*) : Set (α → ℝ) := {f | ∃ c : ℝ, f = Function.const α c}

/-- Definitional unfolding of `constFunctions`. -/
theorem constFunctions_def (α : Type*) :
    constFunctions α = {f | ∃ c : ℝ, f = Function.const α c} := by rfl

@[simp, grind =]
theorem mem_constFunctions_iff {α : Type*} {f : α → ℝ} :
    f ∈ constFunctions α ↔ ∃ c : ℝ, f = Function.const α c := by rfl

/-- A function belongs to `constFunctions α` if and only if all of its values agree. -/
theorem mem_constFunctions_iff_forall_eq {α : Type*} {f : α → ℝ} :
    f ∈ constFunctions α ↔ ∀ x y : α, f x = f y := by
  constructor
  · rintro ⟨c, rfl⟩ x y; rfl
  · intro h
    rcases isEmpty_or_nonempty α with hE | ⟨⟨x₀⟩⟩
    · exact ⟨0, funext fun x ↦ isEmptyElim x⟩
    · exact ⟨f x₀, funext fun x ↦ h x x₀⟩

/-- `constFunctions α` is invariant under negation. -/
theorem neg_mem_constFunctions_iff {α : Type*} {f : α → ℝ} :
    -f ∈ constFunctions α ↔ f ∈ constFunctions α := by
  simp only [mem_constFunctions_iff_forall_eq, Pi.neg_apply, neg_inj]

end ConstFunctions

section PartialLipschitzMetric

variable {S : Type*} {X : S → Type*} [∀ s, MetricSpace (X s)]

/-- On a product of metric spaces, for $c \ge 0$ one has $\Delta_s(f) \le c$ if and only if
$f(x) - f(y) \le c \, d_s(x_s, y_s)$ for every pair $x, y$ agreeing outside $s$. -/
theorem partialLipschitz_le_ofReal_iff {s : S} {f : (∀ t, X t) → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    partialLipschitz s f ≤ ENNReal.ofReal c ↔
      ∀ x y : ∀ t, X t, (∀ t ≠ s, x t = y t) → f x - f y ≤ c * dist (x s) (y s) := by
  rw [partialLipschitz_le_iff]
  have hne_coord {x y : ∀ t, X t} (hxy : x ≠ y) (hts : ∀ t ≠ s, x t = y t) :
      0 < dist (x s) (y s) :=
    dist_pos.mpr fun hxs ↦ hxy (funext fun t ↦ by
      rcases eq_or_ne t s with rfl | h; exacts [hxs, hts t h])
  constructor
  · intro h x y hts
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · exact (div_le_iff₀ (hne_coord hxy hts)).mp ((ENNReal.ofReal_le_ofReal_iff hc).mp
        (h x y hxy hts))
  · exact fun h x y hxy hts ↦
      ENNReal.ofReal_le_ofReal ((div_le_iff₀ (hne_coord hxy hts)).mpr (h x y hts))

/-- Single-site Lipschitz bound: when $\Delta_s(f) < \infty$ and $x, y$ agree outside site $s$,
$f(x) - f(y) \le \Delta_s(f) \, d_s(x_s, y_s)$. -/
theorem sub_le_toReal_partialLipschitz_mul_dist {s : S} {f : (∀ t, X t) → ℝ}
    (hf : partialLipschitz s f ≠ ⊤) {x y : ∀ t, X t} (hxy : ∀ t ≠ s, x t = y t) :
    f x - f y ≤ (partialLipschitz s f).toReal * dist (x s) (y s) := by
  have hle : partialLipschitz s f ≤ ENNReal.ofReal (partialLipschitz s f).toReal := by
    rw [ENNReal.ofReal_toReal hf]
  exact (partialLipschitz_le_ofReal_iff ENNReal.toReal_nonneg).mp hle x y hxy

end PartialLipschitzMetric

/-! ### Dobrushin distance and Steif distance -/

section CouplingNonempty

variable {S : Type*} {X : S → Type*} [∀ s, MeasurableSpace (X s)]

/-- Every pair of probability measures admits a coupling, witnessed by `TauCeti.Coupling.prod`. -/
theorem nonempty_setOf_isCoupling (μ ν : ProbabilityMeasure (∀ s, X s)) :
    {m : Measure ((∀ s, X s) × (∀ s, X s)) |
      TauCeti.IsCoupling m μ.toMeasure ν.toMeasure}.Nonempty :=
  ⟨(TauCeti.Coupling.prod μ ν).1.toMeasure, (TauCeti.Coupling.prod μ ν).2⟩

end CouplingNonempty

section Distances

variable {S : Type*} {X : S → Type*} [∀ s, PseudoMetricSpace (X s)] [∀ s, MeasurableSpace (X s)]

/-- Dobrushin distance
$D(\mu, \nu) = \sup_{f \in \mathcal{F} \setminus \mathcal{C}} (\mu(f) - \nu(f)) / \|f\|$
between probability measures on $\prod_{s \in S} X_s$. -/
noncomputable def dobrushinDist (μ ν : ProbabilityMeasure (∀ s, X s)) : ℝ :=
  sSup ((fun f ↦ (∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure) /
    (dobrushinSeminorm f).toReal) '' (dobrushinSmooth \ constFunctions (∀ s, X s)))

/-- Definitional unfolding of `dobrushinDist`. -/
theorem dobrushinDist_def (μ ν : ProbabilityMeasure (∀ s, X s)) :
    dobrushinDist μ ν =
      sSup ((fun f ↦ (∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure) /
        (dobrushinSeminorm f).toReal) '' (dobrushinSmooth \ constFunctions (∀ s, X s))) := by rfl

/-- The Dobrushin distance from any probability measure to itself is zero. -/
@[simp]
theorem dobrushinDist_self (μ : ProbabilityMeasure (∀ s, X s)) : dobrushinDist μ μ = 0 := by
  rw [dobrushinDist_def]
  rcases (dobrushinSmooth (X := X) \ constFunctions (∀ s, X s)).eq_empty_or_nonempty with hE | hN
  · simp [hE]
  · have himg : ((fun f : (∀ s, X s) → ℝ ↦
        (∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂μ.toMeasure) / (dobrushinSeminorm f).toReal) ''
        (dobrushinSmooth \ constFunctions (∀ s, X s))) = {0} := by
      ext r
      simp only [mem_image, sub_self, zero_div, exists_and_right, mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun hr ↦ ⟨hN, hr.symm⟩⟩
    rw [himg, csSup_singleton]

private lemma dobrushinDist_image_sub (μ ν : ProbabilityMeasure (∀ s, X s)) :
    ((fun f ↦ (∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure) / (dobrushinSeminorm f).toReal) ''
      (dobrushinSmooth \ constFunctions (∀ s, X s))) ⊆
    ((fun f ↦ (∫ x, f x ∂ν.toMeasure - ∫ x, f x ∂μ.toMeasure) / (dobrushinSeminorm f).toReal) ''
      (dobrushinSmooth \ constFunctions (∀ s, X s))) := by
  rintro _ ⟨f, ⟨hf, hnc⟩, rfl⟩
  refine ⟨-f, ⟨neg_mem_dobrushinSmooth hf, fun h ↦ hnc (neg_mem_constFunctions_iff.mp h)⟩, ?_⟩
  simp only [Pi.neg_apply, integral_neg, dobrushinSeminorm_neg]; ring

/-- Symmetry of the Dobrushin distance: $D(\mu, \nu) = D(\nu, \mu)$. -/
theorem dobrushinDist_comm (μ ν : ProbabilityMeasure (∀ s, X s)) :
    dobrushinDist μ ν = dobrushinDist ν μ := by
  rw [dobrushinDist_def, dobrushinDist_def]
  exact congrArg sSup (Subset.antisymm (dobrushinDist_image_sub μ ν) (dobrushinDist_image_sub ν μ))

/-- Nonnegativity of the Dobrushin distance: $0 \le D(\mu, \nu)$. -/
theorem dobrushinDist_nonneg (μ ν : ProbabilityMeasure (∀ s, X s)) :
    0 ≤ dobrushinDist μ ν := by
  rw [dobrushinDist_def]
  set A := (fun f ↦ (∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure) /
    (dobrushinSeminorm f).toReal) '' (dobrushinSmooth \ constFunctions (∀ s, X s))
  rcases A.eq_empty_or_nonempty with hE | ⟨r, hr⟩
  · simp [hE]
  · by_cases hBdd : BddAbove A
    · have hnr : -r ∈ A := by
        rcases hr with ⟨f, ⟨hf, hnc⟩, rfl⟩
        refine ⟨-f, ⟨neg_mem_dobrushinSmooth hf,
          fun h ↦ hnc (neg_mem_constFunctions_iff.mp h)⟩, ?_⟩
        simp only [Pi.neg_apply, integral_neg, dobrushinSeminorm_neg]; ring
      linarith [le_csSup hBdd hr, le_csSup hBdd hnr]
    · simp [Real.sSup_of_not_bddAbove hBdd]

/-- Steif distance $\bar{d}(\mu, \nu) = \inf_{m \in M(\mu, \nu)} \sup_{s \in S} m(d_s)$ between
probability measures on $\prod_{s \in S} X_s$. -/
noncomputable def steifDist (μ ν : ProbabilityMeasure (∀ s, X s)) : ℝ :=
  sInf ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦
    sSup (Set.range fun s : S ↦ ∫ z, coordDist X s z ∂m)) ''
    {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure})

/-- Definitional unfolding of `steifDist`. -/
theorem steifDist_def (μ ν : ProbabilityMeasure (∀ s, X s)) :
    steifDist μ ν =
      sInf ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦
        sSup (Set.range fun s : S ↦ ∫ z, coordDist X s z ∂m)) ''
        {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure}) := by rfl

/-- The set of coupling supremum costs in `steifDist` is bounded below by `0`. -/
theorem bddBelow_steifDist_image (μ ν : ProbabilityMeasure (∀ s, X s)) :
    BddBelow ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦
      sSup (Set.range fun s : S ↦ ∫ z, coordDist X s z ∂m)) ''
      {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨m, -, rfl⟩
  exact Real.sSup_nonneg (by rintro _ ⟨s, rfl⟩; exact integral_nonneg (coordDist_nonneg X s))

/-- `steifDist μ ν` is the greatest lower bound of $\sup_{s \in S} m(d_s)$ over all couplings $m$
of $\mu$ and $\nu$. -/
theorem isGLB_steifDist (μ ν : ProbabilityMeasure (∀ s, X s)) :
    IsGLB ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦
      sSup (Set.range fun s : S ↦ ∫ z, coordDist X s z ∂m)) ''
      {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure}) (steifDist μ ν) :=
  isGLB_csInf ((nonempty_setOf_isCoupling μ ν).image _) (bddBelow_steifDist_image μ ν)

/-- Nonnegativity of the Steif distance: $0 \le \bar{d}(\mu, \nu)$. -/
theorem steifDist_nonneg (μ ν : ProbabilityMeasure (∀ s, X s)) : 0 ≤ steifDist μ ν :=
  (isGLB_steifDist μ ν).2 fun _ ⟨_, _, hr⟩ ↦ hr ▸
    Real.sSup_nonneg (by rintro _ ⟨s, rfl⟩; exact integral_nonneg (coordDist_nonneg X s))

/-- The Steif distance from any probability measure to itself is zero. -/
@[simp]
theorem steifDist_self (μ : ProbabilityMeasure (∀ s, X s)) : steifDist μ μ = 0 := by
  refine le_antisymm ?_ (steifDist_nonneg μ μ)
  have hmem : μ.toMeasure.diagonalCoupling ∈
      {m : Measure ((∀ s, X s) × (∀ s, X s)) | TauCeti.IsCoupling m μ.toMeasure μ.toMeasure} :=
    μ.toMeasure.isCoupling_diagonalCoupling
  have hle := (isGLB_steifDist μ μ).1 (mem_image_of_mem _ hmem)
  have hzero (s : S) : ∫ z, coordDist X s z ∂μ.toMeasure.diagonalCoupling = 0 := by
    rw [← μ.toMeasure.measurePreserving_diagonal.map_eq]
    by_cases hint : Integrable (coordDist X s) (μ.toMeasure.map fun x : ∀ t, X t ↦ (x, x))
    · rw [integral_map (measurable_id'.prodMk measurable_id').aemeasurable
        hint.aestronglyMeasurable]
      simp
    · exact integral_undef hint
  have hsup : sSup (Set.range fun s : S ↦
      ∫ z, coordDist X s z ∂μ.toMeasure.diagonalCoupling) = 0 := by
    simp_rw [hzero]
    rcases isEmpty_or_nonempty S with hE | hN
    · rw [Set.range_eq_empty, Real.sSup_empty]
    · rw [Set.range_const, csSup_singleton]
  linarith

/-- Symmetry of the Steif distance: $\bar{d}(\mu, \nu) = \bar{d}(\nu, \mu)$. -/
theorem steifDist_comm (μ ν : ProbabilityMeasure (∀ s, X s)) :
    steifDist μ ν = steifDist ν μ := by
  have hint (m : Measure ((∀ s, X s) × (∀ s, X s))) (s : S) :
      ∫ z, coordDist X s z ∂(m.map Prod.swap) = ∫ z, coordDist X s z ∂m := by
    change ∫ z, coordDist X s z ∂(m.map MeasurableEquiv.prodComm) = _
    rw [integral_map_equiv]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ coordDist_swap X s z)
  have hsub (μ₁ ν₁ : ProbabilityMeasure (∀ s, X s)) :
      ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦
        sSup (Set.range fun s : S ↦ ∫ z, coordDist X s z ∂m)) ''
        {m | TauCeti.IsCoupling m μ₁.toMeasure ν₁.toMeasure}) ⊆
      ((fun m : Measure ((∀ s, X s) × (∀ s, X s)) ↦
        sSup (Set.range fun s : S ↦ ∫ z, coordDist X s z ∂m)) ''
        {m | TauCeti.IsCoupling m ν₁.toMeasure μ₁.toMeasure}) := by
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨m.map Prod.swap, hm.swap, by simp_rw [hint]⟩
  rw [steifDist_def, steifDist_def]
  exact congrArg sInf (Subset.antisymm (hsub μ ν) (hsub ν μ))

end Distances

section SteifDistBound

variable {S : Type*} {X : S → Type*} [∀ s, PseudoMetricSpace (X s)]
  [∀ s, SecondCountableTopology (X s)] [∀ s, MeasurableSpace (X s)] [∀ s, BorelSpace (X s)]

/-- Under uniformly bounded site diameters, the Steif distance $\bar{d}(\mu, \nu)$ is at most
$\sup_{t \in S} \mathrm{diam}(X_t)$. -/
theorem steifDist_le_toReal_iSup_ediam
    (hdiam : (⨆ t : S, Metric.ediam (Set.univ : Set (X t))) < ⊤)
    (μ ν : ProbabilityMeasure (∀ s, X s)) :
    steifDist μ ν ≤ (⨆ t : S, Metric.ediam (Set.univ : Set (X t))).toReal := by
  let m₀ := (TauCeti.Coupling.prod μ ν).1.toMeasure
  have hm₀ : m₀ ∈ {m | TauCeti.IsCoupling m μ.toMeasure ν.toMeasure} :=
    (TauCeti.Coupling.prod μ ν).2
  refine (isGLB_steifDist μ ν).1 (mem_image_of_mem _ hm₀) |>.trans ?_
  rcases isEmpty_or_nonempty S with hE | hN
  · simp only [Set.range_eq_empty, Real.sSup_empty]; exact ENNReal.toReal_nonneg
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨s, rfl⟩; exact integral_coordDist_le_toReal_iSup_ediam hdiam s m₀

end SteifDistBound

/-! ### Simplex weights, weighted coordinate cost, and Lipschitz function sets -/

section WeightedCost

/-- Sub-probability weight simplex
$E = \{e \in \mathbb{R}_+^S : \mathrm{Summable}(e) \wedge \sum_{s \in S} e_s \le 1\}$. -/
def dobrushinSimplex (S : Type*) : Set (S → ℝ) :=
  {e | (∀ s, 0 ≤ e s) ∧ Summable e ∧ ∑' s, e s ≤ 1}

/-- Definitional unfolding of `dobrushinSimplex`. -/
theorem dobrushinSimplex_def (S : Type*) :
    dobrushinSimplex S = {e | (∀ s, 0 ≤ e s) ∧ Summable e ∧ ∑' s, e s ≤ 1} := by rfl

@[simp, grind =]
theorem mem_dobrushinSimplex_iff {S : Type*} {e : S → ℝ} :
    e ∈ dobrushinSimplex S ↔ (∀ s, 0 ≤ e s) ∧ Summable e ∧ ∑' s, e s ≤ 1 := by rfl

/-- The zero weight vector belongs to `dobrushinSimplex S`. -/
theorem zero_mem_dobrushinSimplex (S : Type*) : (0 : S → ℝ) ∈ dobrushinSimplex S := by
  rw [mem_dobrushinSimplex_iff]; exact ⟨fun _ ↦ le_rfl, summable_zero, by simp⟩

/-- `dobrushinSimplex S` is always nonempty. -/
theorem nonempty_dobrushinSimplex (S : Type*) : (dobrushinSimplex S).Nonempty :=
  ⟨0, zero_mem_dobrushinSimplex S⟩

variable {S : Type*} {X : S → Type*} [∀ s, PseudoMetricSpace (X s)]

/-- Weighted coordinate semi-metric $c_e(z) = \sum_{s \in S} e_s d_s(z)$ on $X \times X$. -/
noncomputable def weightedCoordCost (e : S → ℝ) (z : (∀ s, X s) × (∀ s, X s)) : ℝ :=
  ∑' s : S, e s * coordDist X s z

/-- Definitional unfolding of `weightedCoordCost`. -/
theorem weightedCoordCost_def (e : S → ℝ) (z : (∀ s, X s) × (∀ s, X s)) :
    weightedCoordCost (X := X) e z = ∑' s : S, e s * coordDist X s z := by rfl

@[simp, grind =]
theorem weightedCoordCost_apply (e : S → ℝ) (z : (∀ s, X s) × (∀ s, X s)) :
    weightedCoordCost (X := X) e z = ∑' s : S, e s * coordDist X s z := by rfl

/-- Set $F_e = \{f : X \to \mathbb{R} \mid \forall x, y \in X,\; f(x) - f(y) \le c_e(x, y)\}$ of
functions that are $1$-Lipschitz with respect to `weightedCoordCost e`. -/
def weightedLipschitzSet (e : S → ℝ) : Set ((∀ s, X s) → ℝ) :=
  {f | ∀ x y, f x - f y ≤ weightedCoordCost e (x, y)}

/-- Definitional unfolding of `weightedLipschitzSet`. -/
theorem weightedLipschitzSet_def (e : S → ℝ) :
    weightedLipschitzSet (X := X) e = {f | ∀ x y, f x - f y ≤ weightedCoordCost e (x, y)} := by rfl

@[simp, grind =]
theorem mem_weightedLipschitzSet_iff {e : S → ℝ} {f : (∀ s, X s) → ℝ} :
    f ∈ weightedLipschitzSet (X := X) e ↔ ∀ x y, f x - f y ≤ weightedCoordCost e (x, y) := by rfl

/-- `weightedCoordCost e` vanishes on the diagonal $(x, x)$ for every $e : S \to \mathbb{R}$. -/
theorem weightedCoordCost_self (e : S → ℝ) (x : ∀ s, X s) :
    weightedCoordCost (X := X) e (x, x) = 0 := by simp

/-- `weightedCoordCost e` is symmetric in $(x, y)$ for every $e : S \to \mathbb{R}$. -/
theorem weightedCoordCost_symm (e : S → ℝ) (x y : ∀ s, X s) :
    weightedCoordCost (X := X) e (x, y) = weightedCoordCost (X := X) e (y, x) := by
  simp_rw [weightedCoordCost_apply, coordDist_apply, dist_comm]

/-- For $e \in E$, `weightedCoordCost e` is nonnegative everywhere. -/
theorem weightedCoordCost_nonneg {e : S → ℝ} (he : e ∈ dobrushinSimplex S)
    (z : (∀ s, X s) × (∀ s, X s)) : 0 ≤ weightedCoordCost (X := X) e z :=
  tsum_nonneg fun s ↦ mul_nonneg (he.1 s) dist_nonneg

/-- For $e \in E$, every constant function belongs to `weightedLipschitzSet e`. -/
theorem const_mem_weightedLipschitzSet {e : S → ℝ} (he : e ∈ dobrushinSimplex S) (c : ℝ) :
    Function.const (∀ s, X s) c ∈ weightedLipschitzSet (X := X) e := by
  intro x y; rw [Function.const_apply, Function.const_apply, sub_self]
  exact weightedCoordCost_nonneg he (x, y)

/-- For $e \in E$, the zero function belongs to `weightedLipschitzSet e`. -/
theorem zero_mem_weightedLipschitzSet {e : S → ℝ} (he : e ∈ dobrushinSimplex S) :
    (0 : (∀ s, X s) → ℝ) ∈ weightedLipschitzSet (X := X) e :=
  const_mem_weightedLipschitzSet he 0

/-- For $e \in E$, `weightedLipschitzSet e` is nonempty. -/
theorem nonempty_weightedLipschitzSet {e : S → ℝ} (he : e ∈ dobrushinSimplex S) :
    (weightedLipschitzSet (X := X) e).Nonempty :=
  ⟨0, zero_mem_weightedLipschitzSet he⟩

/-- For any $f \in F_e$, $|f(x) - f(y)| \le c_e(x, y)$ for all $x, y \in X$. -/
theorem abs_sub_le_weightedCoordCost {e : S → ℝ} {f : (∀ s, X s) → ℝ}
    (hf : f ∈ weightedLipschitzSet (X := X) e) (x y : ∀ s, X s) :
    |f x - f y| ≤ weightedCoordCost e (x, y) :=
  abs_sub_le_iff.mpr ⟨hf x y, by rw [weightedCoordCost_symm]; exact hf y x⟩

/-- Under uniformly bounded site diameters, `fun s ↦ e s * coordDist X s z` is summable for every
nonnegative summable weight family `e` (in particular every `e ∈ dobrushinSimplex S`). -/
theorem summable_mul_coordDist_of_summable
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤) {e : S → ℝ}
    (he_nonneg : ∀ s, 0 ≤ e s) (he_sum : Summable e) (z : (∀ s, X s) × (∀ s, X s)) :
    Summable fun s : S ↦ e s * coordDist X s z :=
  Summable.of_nonneg_of_le (fun s ↦ mul_nonneg (he_nonneg s) (coordDist_nonneg X s z))
    (fun s ↦ mul_le_mul_of_nonneg_left (coordDist_le_toReal_iSup_ediam hdiam s z) (he_nonneg s))
    (he_sum.mul_right _)

/-- Under uniformly bounded site diameters and $e \in E$, `fun s ↦ e s * coordDist X s z` is
summable. -/
theorem summable_mul_coordDist (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    {e : S → ℝ} (he : e ∈ dobrushinSimplex S) (z : (∀ s, X s) × (∀ s, X s)) :
    Summable fun s : S ↦ e s * coordDist X s z :=
  summable_mul_coordDist_of_summable hdiam he.1 he.2.1 z

/-- Under uniformly bounded site diameters and $e \in E$, the weighted coordinate cost $c_e$ is
continuous for the product topology on $X \times X$. -/
theorem continuous_weightedCoordCost (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    {e : S → ℝ} (he : e ∈ dobrushinSimplex S) : Continuous (weightedCoordCost (X := X) e) := by
  unfold weightedCoordCost
  refine continuous_tsum (fun s ↦ continuous_const.mul (continuous_coordDist X s))
    (he.2.1.mul_right (⨆ t : S, Metric.ediam (Set.univ : Set (X t))).toReal) fun s z ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (he.1 s) (coordDist_nonneg X s z))]
  exact mul_le_mul_of_nonneg_left (coordDist_le_toReal_iSup_ediam hdiam s z) (he.1 s)

/-- Triangle inequality for the weighted coordinate semi-metric $c_e$ when $e \in E$ and site
diameters are uniformly bounded. -/
theorem weightedCoordCost_triangle (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    {e : S → ℝ} (he : e ∈ dobrushinSimplex S) (x y z : ∀ s, X s) :
    weightedCoordCost (X := X) e (x, z) ≤
      weightedCoordCost (X := X) e (x, y) + weightedCoordCost (X := X) e (y, z) := by
  have hxy := summable_mul_coordDist hdiam he (x, y)
  have hyz := summable_mul_coordDist hdiam he (y, z)
  have hxz := summable_mul_coordDist hdiam he (x, z)
  rw [weightedCoordCost_def, weightedCoordCost_def, weightedCoordCost_def, ← hxy.tsum_add hyz]
  refine hxz.tsum_le_tsum (fun s ↦ ?_) (hxy.add hyz)
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (coordDist_triangle X s x y z) (he.1 s)

/-- Under uniformly bounded site diameters and $e \in E$, $c_e(z)$ is bounded above by
$\sup_{s \in S} \mathrm{diam}(X_s)$. -/
theorem weightedCoordCost_le_toReal_iSup_ediam
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤) {e : S → ℝ}
    (he : e ∈ dobrushinSimplex S) (z : (∀ s, X s) × (∀ s, X s)) :
    weightedCoordCost (X := X) e z ≤ (⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal := by
  set D : ℝ := (⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal
  calc
    weightedCoordCost (X := X) e z ≤ ∑' s : S, e s * D :=
      (summable_mul_coordDist hdiam he z).tsum_le_tsum
        (fun s ↦ mul_le_mul_of_nonneg_left (coordDist_le_toReal_iSup_ediam hdiam s z) (he.1 s))
        (he.2.1.mul_right D)
    _ = (∑' s : S, e s) * D := tsum_mul_right
    _ ≤ 1 * D := mul_le_mul_of_nonneg_right he.2.2 ENNReal.toReal_nonneg
    _ = D := one_mul D

/-- Under uniformly bounded site diameters and $e \in E$, the range of `weightedCoordCost e` is
bounded above. -/
theorem bddAbove_range_weightedCoordCost
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤) {e : S → ℝ}
    (he : e ∈ dobrushinSimplex S) : BddAbove (Set.range (weightedCoordCost (X := X) e)) :=
  ⟨(⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal, by
    rintro _ ⟨z, rfl⟩; exact weightedCoordCost_le_toReal_iSup_ediam hdiam he z⟩

/-- Under uniformly bounded site diameters and $e \in E$, every function $f \in F_e$ is continuous
in the product topology. -/
theorem continuous_of_mem_weightedLipschitzSet
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤) {e : S → ℝ}
    (he : e ∈ dobrushinSimplex S) {f : (∀ s, X s) → ℝ}
    (hf : f ∈ weightedLipschitzSet (X := X) e) : Continuous f := by
  rw [continuous_iff_continuousAt]; intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hcont : ContinuousAt (fun x ↦ weightedCoordCost (X := X) e (x, x₀)) x₀ :=
    ((continuous_weightedCoordCost hdiam he).comp
      (continuous_id.prodMk continuous_const)).continuousAt
  have h0 : weightedCoordCost (X := X) e (x₀, x₀) < ε := by rwa [weightedCoordCost_self]
  filter_upwards [hcont.eventually (Iio_mem_nhds h0)] with x hx
  rw [Real.dist_eq]; exact (abs_sub_le_weightedCoordCost hf x x₀).trans_lt hx

/-- Under uniformly bounded site diameters and $e \in E$, every $f \in F_e$ has oscillation at most
$\sup_{s \in S} \mathrm{diam}(X_s)$. -/
theorem abs_sub_le_toReal_iSup_ediam_of_mem_weightedLipschitzSet
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤) {e : S → ℝ}
    (he : e ∈ dobrushinSimplex S) {f : (∀ s, X s) → ℝ}
    (hf : f ∈ weightedLipschitzSet (X := X) e) (x y : ∀ s, X s) :
    |f x - f y| ≤ (⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal :=
  (abs_sub_le_weightedCoordCost hf x y).trans (weightedCoordCost_le_toReal_iSup_ediam hdiam he _)

/-- Under uniformly bounded site diameters and $e \in E$, every $f \in F_e$ is uniformly bounded in
absolute value. -/
theorem exists_abs_le_of_mem_weightedLipschitzSet
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤) {e : S → ℝ}
    (he : e ∈ dobrushinSimplex S) {f : (∀ s, X s) → ℝ}
    (hf : f ∈ weightedLipschitzSet (X := X) e) : ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  rcases isEmpty_or_nonempty (∀ s, X s) with hE | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x ↦ isEmptyElim x⟩
  · refine ⟨|f x₀| + (⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal, fun x ↦ ?_⟩
    have hsub := abs_sub_le_toReal_iSup_ediam_of_mem_weightedLipschitzSet hdiam he hf x x₀
    calc
      |f x| = |f x₀ + (f x - f x₀)| := by ring_nf
      _ ≤ |f x₀| + |f x - f x₀| := abs_add_le _ _
      _ ≤ |f x₀| + (⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal := add_le_add_right hsub _

end WeightedCost

section WeightedCostBorel

variable {S : Type*} [Countable S] {X : S → Type*} [∀ s, PseudoMetricSpace (X s)]
  [∀ s, SecondCountableTopology (X s)] [∀ s, MeasurableSpace (X s)] [∀ s, BorelSpace (X s)]

/-- On a countable product of second-countable Borel pseudo-metric spaces of uniformly bounded
diameter, `weightedCoordCost e` ($e \in E$) is integrable against every finite measure on
$X \times X$. -/
theorem integrable_weightedCoordCost
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤) {e : S → ℝ}
    (he : e ∈ dobrushinSimplex S) (m : Measure ((∀ s, X s) × (∀ s, X s))) [IsFiniteMeasure m] :
    Integrable (weightedCoordCost (X := X) e) m := by
  refine Integrable.of_bound (continuous_weightedCoordCost hdiam he).measurable.aestronglyMeasurable
    (⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (weightedCoordCost_nonneg he z)]
  exact weightedCoordCost_le_toReal_iSup_ediam hdiam he z

/-- On a countable product of second-countable Borel pseudo-metric spaces of uniformly bounded
diameter, every $f \in F_e$ ($e \in E$) is integrable against every finite measure on $X$. -/
theorem integrable_of_mem_weightedLipschitzSet
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤) {e : S → ℝ}
    (he : e ∈ dobrushinSimplex S) {f : (∀ s, X s) → ℝ}
    (hf : f ∈ weightedLipschitzSet (X := X) e) (μ : Measure (∀ s, X s)) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_mem_weightedLipschitzSet hdiam he hf
  refine Integrable.of_bound
    (continuous_of_mem_weightedLipschitzSet hdiam he hf).measurable.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; exact hC x

end WeightedCostBorel

/-! ### Sequential coordinate replacement, unit-ball union, and iterated supremum -/

section SequentialReplacement

variable {S : Type*} [Countable S] {X : S → Type*} [∀ s, MetricSpace (X s)]

/-- Sequential coordinate-replacement bound: for a countable index set $S$, metric spaces $X_s$ of
uniformly bounded diameter, and $f \in \mathcal{F}$, one has
$f(x) - f(y) \le \sum_{s \in S} \Delta_s(f) \, d_s(x_s, y_s)$ for all
$x, y \in \prod_{s \in S} X_s$. -/
theorem sub_le_weightedCoordCost_toReal_partialLipschitz
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤) {f : (∀ s, X s) → ℝ}
    (hf : f ∈ dobrushinSmooth) (x y : ∀ s, X s) :
    f x - f y ≤ weightedCoordCost (fun s ↦ (partialLipschitz s f).toReal) (x, y) := by
  classical
  obtain ⟨enc, henc⟩ := exists_injective_nat S
  let δ : S → ℝ := fun s ↦ (partialLipschitz s f).toReal
  have hδ_nonneg : ∀ s, 0 ≤ δ s := fun _ ↦ ENNReal.toReal_nonneg
  have hfin : ∀ s, partialLipschitz s f ≠ ⊤ :=
    partialLipschitz_ne_top_of_dobrushinSeminorm_lt_top hf.2
  have hcost_sum : Summable fun s : S ↦ δ s * coordDist X s (x, y) :=
    summable_mul_coordDist_of_summable hdiam hδ_nonneg
      (summable_toReal_partialLipschitz hf.2) (x, y)
  let xSeq : ℕ → ∀ s, X s := fun N s ↦ if enc s < N then y s else x s
  have htele (M : ℕ) : ∃ F : Finset S, (∀ s ∈ F, enc s < M) ∧
      f x - f (xSeq M) ≤ ∑ s ∈ F, δ s * coordDist X s (x, y) := by
    induction M with
    | zero =>
      have hx0 : xSeq 0 = x := funext fun s ↦ by simp [xSeq]
      exact ⟨∅, by simp, by simp [hx0]⟩
    | succ M ih =>
      obtain ⟨F, hFM, hle⟩ := ih
      by_cases hex : ∃ s₀ : S, enc s₀ = M
      · obtain ⟨s₀, hs₀⟩ := hex
        have hs₀_not_mem : s₀ ∉ F := fun hmem ↦ (ne_of_lt (hFM s₀ hmem)) hs₀
        refine ⟨insert s₀ F, fun s hs ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hs with rfl | hsF
          · omega
          · exact Nat.lt_succ_of_lt (hFM s hsF)
        · have hagree : ∀ t ≠ s₀, xSeq M t = xSeq (M + 1) t := fun t ht ↦ by
            have hne : enc t ≠ M := fun hEq ↦ ht (henc (hEq.trans hs₀.symm))
            have hiff : (enc t < M) ↔ (enc t < M + 1) := by omega
            simp only [xSeq, hiff]
          have hstep : f (xSeq M) - f (xSeq (M + 1)) ≤ δ s₀ * coordDist X s₀ (x, y) := by
            have h1 := sub_le_toReal_partialLipschitz_mul_dist (hfin s₀) hagree
            have hxM : xSeq M s₀ = x s₀ := by simp [xSeq, hs₀]
            have hxM1 : xSeq (M + 1) s₀ = y s₀ := by simp [xSeq, hs₀]
            simpa only [hxM, hxM1, coordDist_apply] using h1
          rw [Finset.sum_insert hs₀_not_mem]; linarith
      · push Not at hex
        have hsame : xSeq (M + 1) = xSeq M := funext fun t ↦ by
          have hne : enc t ≠ M := hex t
          have hiff : (enc t < M + 1) ↔ (enc t < M) := by omega
          simp only [xSeq, hiff]
        exact ⟨F, fun s hs ↦ Nat.lt_succ_of_lt (hFM s hs), by rwa [hsame]⟩
  have hM_bound (M : ℕ) : f x - f (xSeq M) ≤ weightedCoordCost δ (x, y) := by
    obtain ⟨F, -, hle⟩ := htele M
    exact hle.trans (hcost_sum.sum_le_tsum F fun s _ ↦ mul_nonneg (hδ_nonneg s) dist_nonneg)
  have htend_x : Tendsto xSeq atTop (𝓝 y) := by
    rw [tendsto_pi_nhds]; intro s
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (enc s)] with M hM; simp [xSeq, hM]
  exact le_of_tendsto (tendsto_const_nhds.sub (hf.1.tendsto y |>.comp htend_x))
    (Eventually.of_forall hM_bound)

/-- Under uniformly bounded site diameters on a countable product of metric spaces, a Dobrushin
smooth function is constant if and only if its Dobrushin semi-norm vanishes. -/
theorem mem_constFunctions_iff_dobrushinSeminorm_eq_zero
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤) {f : (∀ s, X s) → ℝ}
    (hf : f ∈ dobrushinSmooth) :
    f ∈ constFunctions (∀ s, X s) ↔ dobrushinSeminorm f = 0 := by
  refine ⟨by rintro ⟨c, rfl⟩; exact dobrushinSeminorm_const c, fun h0 ↦ ?_⟩
  rw [mem_constFunctions_iff_forall_eq]; intro x y
  have hp (s : S) : (partialLipschitz s f).toReal = 0 := by
    have hs0 : partialLipschitz s f = 0 :=
      le_bot_iff.mp ((partialLipschitz_le_dobrushinSeminorm s f).trans h0.le)
    simp [hs0]
  have hxy := sub_le_weightedCoordCost_toReal_partialLipschitz hdiam hf x y
  have hyx := sub_le_weightedCoordCost_toReal_partialLipschitz hdiam hf y x
  simp only [weightedCoordCost_apply, hp, zero_mul, tsum_zero] at hxy hyx; linarith

/-- Under uniformly bounded site diameters on a countable product of metric spaces, a function
belongs to $\mathcal{F} \setminus \mathcal{C}$ if and only if it belongs to $\mathcal{F}$ and has
strictly positive finite Dobrushin semi-norm. -/
theorem mem_dobrushinSmooth_diff_constFunctions_iff
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤) {f : (∀ s, X s) → ℝ} :
    f ∈ dobrushinSmooth \ constFunctions (∀ s, X s) ↔
      f ∈ dobrushinSmooth ∧ 0 < (dobrushinSeminorm f).toReal := by
  refine ⟨fun ⟨hf, hnc⟩ ↦ ⟨hf, ENNReal.toReal_pos
    (fun h0 ↦ hnc ((mem_constFunctions_iff_dobrushinSeminorm_eq_zero hdiam hf).mpr h0)) hf.2.ne⟩,
    fun ⟨hf, hpos⟩ ↦ ⟨hf, fun hc ↦ ?_⟩⟩
  have h0 := (mem_constFunctions_iff_dobrushinSeminorm_eq_zero hdiam hf).mp hc
  simp [h0] at hpos

/-- Unit-ball decomposition: on a countable product of metric spaces of uniformly bounded diameter,
$\{f \in \mathcal{F} : \|f\| \le 1\} = \bigcup_{e \in E} F_e$. -/
theorem dobrushinSmooth_unitBall_eq_biUnion
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤) :
    {f ∈ dobrushinSmooth (X := X) | dobrushinSeminorm f ≤ 1} =
      ⋃ e ∈ dobrushinSimplex S, weightedLipschitzSet (X := X) e := by
  ext f
  simp only [Set.mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hf, hle1⟩
    refine ⟨fun s ↦ (partialLipschitz s f).toReal,
      ⟨fun _ ↦ ENNReal.toReal_nonneg, summable_toReal_partialLipschitz hf.2, ?_⟩,
      sub_le_weightedCoordCost_toReal_partialLipschitz hdiam hf⟩
    rw [tsum_toReal_partialLipschitz hf.2]
    exact ENNReal.toReal_mono ENNReal.one_ne_top hle1
  · rintro ⟨e, he, hf⟩
    have hle_site (s : S) : partialLipschitz s f ≤ ENNReal.ofReal (e s) := by
      rw [partialLipschitz_le_ofReal_iff (he.1 s)]; intro x y hts
      refine (hf x y).trans_eq ?_
      rw [weightedCoordCost_apply, tsum_eq_single s]
      · simp
      · intro t ht; simp [coordDist_apply, hts t ht]
    have hsem : dobrushinSeminorm f ≤ 1 := by
      calc
        dobrushinSeminorm f ≤ ∑' s : S, ENNReal.ofReal (e s) := tsum_le_tsum hle_site
        _ = ENNReal.ofReal (∑' s : S, e s) := (ENNReal.ofReal_tsum_of_nonneg he.1 he.2.1).symm
        _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal he.2.2
        _ = 1 := ENNReal.ofReal_one
    exact ⟨⟨continuous_of_mem_weightedLipschitzSet hdiam he hf,
      hsem.trans_lt ENNReal.one_lt_top⟩, hsem⟩

end SequentialReplacement

section ObjectiveNonempty

variable {S : Type*} {X : S → Type*} [∀ s, PseudoMetricSpace (X s)] [∀ s, MeasurableSpace (X s)]

/-- For every $e \in E$, the objective set $\{\mu(f) - \nu(f) : f \in F_e\}$ is nonempty. -/
theorem nonempty_image_weightedLipschitzSet {e : S → ℝ} (he : e ∈ dobrushinSimplex S)
    (μ ν : ProbabilityMeasure (∀ s, X s)) :
    ((fun f : (∀ s, X s) → ℝ ↦ ∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure) ''
      weightedLipschitzSet e).Nonempty :=
  (nonempty_weightedLipschitzSet he).image _

/-- The unit-ball objective set $\{\mu(f) - \nu(f) : f \in \mathcal{F},\; \|f\| \le 1\}$ is
nonempty. -/
theorem nonempty_image_unitBall_dobrushinSmooth (μ ν : ProbabilityMeasure (∀ s, X s)) :
    ((fun f : (∀ s, X s) → ℝ ↦ ∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure) ''
      {f ∈ dobrushinSmooth | dobrushinSeminorm f ≤ 1}).Nonempty :=
  ⟨0, 0, ⟨zero_mem_dobrushinSmooth, by simp⟩, by simp⟩

/-- The outer image set $\{\sup_{f \in F_e} (\mu(f) - \nu(f)) : e \in E\}$ is nonempty. -/
theorem nonempty_image_sSup_weightedLipschitzSet (μ ν : ProbabilityMeasure (∀ s, X s)) :
    ((fun e ↦ sSup ((fun f ↦ ∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure) ''
      weightedLipschitzSet e)) '' dobrushinSimplex S).Nonempty :=
  (nonempty_dobrushinSimplex S).image _

end ObjectiveNonempty

section HomogeneityAndEqD2

variable {S : Type*} [Countable S] {X : S → Type*} [∀ s, MetricSpace (X s)]
  [∀ s, SecondCountableTopology (X s)] [∀ s, MeasurableSpace (X s)] [∀ s, BorelSpace (X s)]

/-- Every Dobrushin smooth function on a countable product of second-countable Borel metric spaces
of uniformly bounded diameter is integrable against every finite measure on $X$. -/
theorem integrable_of_mem_dobrushinSmooth
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤) {f : (∀ s, X s) → ℝ}
    (hf : f ∈ dobrushinSmooth) (μ : Measure (∀ s, X s)) [IsFiniteMeasure μ] :
    Integrable f μ := by
  by_cases h0 : dobrushinSeminorm f = 0
  · obtain ⟨c, rfl⟩ := (mem_constFunctions_iff_dobrushinSeminorm_eq_zero hdiam hf).mpr h0
    exact integrable_const c
  · set r := (dobrushinSeminorm f).toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos h0 hf.2.ne
    let g : (∀ s, X s) → ℝ := fun x ↦ r⁻¹ * f x
    have hg_sem : dobrushinSeminorm g ≤ 1 := by
      rw [dobrushinSeminorm_mul_left (inv_nonneg.mpr hr_pos.le),
        ← ENNReal.ofReal_toReal hf.2.ne, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr_pos.le),
        inv_mul_cancel₀ hr_pos.ne', ENNReal.ofReal_one]
    have hg_mem : g ∈ ⋃ e ∈ dobrushinSimplex S, weightedLipschitzSet (X := X) e := by
      rw [← dobrushinSmooth_unitBall_eq_biUnion hdiam]
      exact ⟨mul_left_mem_dobrushinSmooth (inv_nonneg.mpr hr_pos.le) hf, hg_sem⟩
    rcases mem_iUnion₂.mp hg_mem with ⟨e, he, hge⟩
    have hfeq : f = fun x ↦ r * g x := funext fun x ↦ by simp [g, mul_inv_cancel_left₀ hr_pos.ne']
    rw [hfeq]
    exact (integrable_of_mem_weightedLipschitzSet hdiam he hge μ).const_mul r

/-- For $e \in E$ and $f \in F_e$, the integral difference $\mu(f) - \nu(f)$ is bounded above by
$\sup_{s \in S} \mathrm{diam}(X_s)$. -/
theorem integral_sub_integral_le_toReal_iSup_ediam_of_mem_weightedLipschitzSet
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤) {e : S → ℝ}
    (he : e ∈ dobrushinSimplex S) {f : (∀ s, X s) → ℝ}
    (hf : f ∈ weightedLipschitzSet (X := X) e) (μ ν : ProbabilityMeasure (∀ s, X s)) :
    ∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure ≤
      (⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal := by
  have hfμ := integrable_of_mem_weightedLipschitzSet hdiam he hf μ.toMeasure
  have hfν := integrable_of_mem_weightedLipschitzSet hdiam he hf ν.toMeasure
  have hprod := TauCeti.isCoupling_prod μ.toMeasure ν.toMeasure
  rw [← hprod.integral_comp_fst hfμ.aestronglyMeasurable,
    ← hprod.integral_comp_snd hfν.aestronglyMeasurable,
    ← integral_sub (hprod.integrable_comp_fst hfμ) (hprod.integrable_comp_snd hfν)]
  calc
    ∫ z, (f z.1 - f z.2) ∂(μ.toMeasure.prod ν.toMeasure) ≤
        ∫ _, (⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal
          ∂(μ.toMeasure.prod ν.toMeasure) :=
      integral_mono ((hprod.integrable_comp_fst hfμ).sub (hprod.integrable_comp_snd hfν))
        (integrable_const _) fun z ↦
          (hf z.1 z.2).trans (weightedCoordCost_le_toReal_iSup_ediam hdiam he z)
    _ = (⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal := by simp

/-- For every $e \in E$, the objective set $\{\mu(f) - \nu(f) : f \in F_e\}$ is bounded above. -/
theorem bddAbove_image_weightedLipschitzSet
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤) {e : S → ℝ}
    (he : e ∈ dobrushinSimplex S) (μ ν : ProbabilityMeasure (∀ s, X s)) :
    BddAbove ((fun f : (∀ s, X s) → ℝ ↦ ∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure) ''
      weightedLipschitzSet e) :=
  ⟨(⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal, by
    rintro _ ⟨f, hf, rfl⟩
    exact integral_sub_integral_le_toReal_iSup_ediam_of_mem_weightedLipschitzSet hdiam he hf μ ν⟩

/-- Under uniformly bounded site diameters, the unit-ball objective set
$\{\mu(f) - \nu(f) : f \in \mathcal{F},\; \|f\| \le 1\}$ is bounded above. -/
theorem bddAbove_image_unitBall_dobrushinSmooth
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (μ ν : ProbabilityMeasure (∀ s, X s)) :
    BddAbove ((fun f : (∀ s, X s) → ℝ ↦ ∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure) ''
      {f ∈ dobrushinSmooth | dobrushinSeminorm f ≤ 1}) := by
  refine ⟨(⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  rw [dobrushinSmooth_unitBall_eq_biUnion hdiam] at hf
  rcases mem_iUnion₂.mp hf with ⟨e, he, hfe⟩
  exact integral_sub_integral_le_toReal_iSup_ediam_of_mem_weightedLipschitzSet hdiam he hfe μ ν

/-- Degree-one homogeneity reduction: on a countable product of second-countable Borel metric spaces
of uniformly bounded diameter,
$D(\mu, \nu) = \sup \{ \mu(f) - \nu(f) : f \in \mathcal{F},\; \|f\| \le 1 \}$. -/
theorem dobrushinDist_eq_sSup_unitBall
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (μ ν : ProbabilityMeasure (∀ s, X s)) :
    dobrushinDist μ ν =
      sSup ((fun f ↦ ∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure) ''
        {f ∈ dobrushinSmooth | dobrushinSeminorm f ≤ 1}) := by
  set I : ((∀ s, X s) → ℝ) → ℝ := fun f ↦ ∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure
  set A := (fun f ↦ I f / (dobrushinSeminorm f).toReal) ''
    (dobrushinSmooth \ constFunctions (∀ s, X s))
  set B := I '' {f ∈ dobrushinSmooth | dobrushinSeminorm f ≤ 1}
  rcases subsingleton_or_nontrivial (∀ s, X s) with hSub | hNontriv
  · have hA : A = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro _ ⟨f, ⟨-, hnc⟩, -⟩
      exact hnc (mem_constFunctions_iff_forall_eq.mpr fun x y ↦
        congrArg f (Subsingleton.elim x y))
    have hB : B = {0} := by
      ext r; constructor
      · rintro ⟨f, -, rfl⟩
        obtain ⟨x₀⟩ : Nonempty (∀ s, X s) := μ.toMeasure.nonempty_of_neZero
        let c : ℝ := f x₀
        have hfeq : f = Function.const (∀ s, X s) c :=
          funext fun x ↦ congrArg f (Subsingleton.elim x x₀)
        simp [I, hfeq]
      · rintro rfl; exact ⟨0, ⟨zero_mem_dobrushinSmooth, by simp⟩, by simp [I]⟩
    rw [dobrushinDist_def]; change sSup A = sSup B
    rw [hA, hB, Real.sSup_empty, csSup_singleton]
  · have hAB : A ⊆ B := by
      rintro _ ⟨f, hmem, rfl⟩
      obtain ⟨hf, hr_pos⟩ := (mem_dobrushinSmooth_diff_constFunctions_iff hdiam).mp hmem
      set r := (dobrushinSeminorm f).toReal
      let f₁ : (∀ s, X s) → ℝ := fun x ↦ r⁻¹ * f x
      have hf₁_sem : dobrushinSeminorm f₁ ≤ 1 := by
        rw [dobrushinSeminorm_mul_left (inv_nonneg.mpr hr_pos.le),
          ← ENNReal.ofReal_toReal hf.2.ne, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr_pos.le),
          inv_mul_cancel₀ hr_pos.ne', ENNReal.ofReal_one]
      refine ⟨f₁, ⟨mul_left_mem_dobrushinSmooth (inv_nonneg.mpr hr_pos.le) hf, hf₁_sem⟩, ?_⟩
      simp only [I, f₁, integral_const_mul, ← mul_sub, div_eq_inv_mul]; rfl
    have hA_nonempty : A.Nonempty := by
      classical
      obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne (∀ s, X s)
      obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hne
      let e₀ : S → ℝ := fun s ↦ if s = s₀ then 1 else 0
      have he₀ : e₀ ∈ dobrushinSimplex S := by
        refine ⟨fun s ↦ by dsimp only [e₀]; split_ifs <;> norm_num,
          summable_of_ne_finset_zero (s := {s₀}) fun s hs ↦ ?_, ?_⟩
        · simp only [Finset.mem_singleton] at hs; simp [e₀, hs]
        · rw [tsum_eq_single s₀] <;> simp +contextual [e₀]
      let g : (∀ s, X s) → ℝ := fun x ↦ dist (x s₀) (x₁ s₀)
      have hge₀ : g ∈ weightedLipschitzSet e₀ := fun x y ↦ by
        have hcost : weightedCoordCost e₀ (x, y) = dist (x s₀) (y s₀) := by
          rw [weightedCoordCost_apply, tsum_eq_single s₀] <;> simp +contextual [e₀]
        rw [hcost]; exact (le_abs_self _).trans (abs_dist_sub_le (x s₀) (y s₀) (x₁ s₀))
      have hg_unit : g ∈ {f ∈ dobrushinSmooth | dobrushinSeminorm f ≤ 1} := by
        rw [dobrushinSmooth_unitBall_eq_biUnion hdiam]; exact mem_iUnion₂.mpr ⟨e₀, he₀, hge₀⟩
      have hg_nc : g ∉ constFunctions (∀ s, X s) := by
        rw [mem_constFunctions_iff_forall_eq]; intro hconst
        have hgx : g x₁ = g x₂ := hconst x₁ x₂
        simp only [g, dist_self] at hgx
        exact hs₀ (dist_eq_zero.mp hgx.symm).symm
      exact ⟨I g / (dobrushinSeminorm g).toReal, g, ⟨hg_unit.1, hg_nc⟩, rfl⟩
    have hB_bdd : BddAbove B := bddAbove_image_unitBall_dobrushinSmooth hdiam μ ν
    have hA_bdd : BddAbove A := hB_bdd.mono hAB
    rw [dobrushinDist_def]; change sSup A = sSup B
    refine le_antisymm (csSup_le_csSup hB_bdd hA_nonempty hAB) ?_
    refine csSup_le (nonempty_image_unitBall_dobrushinSmooth μ ν) ?_
    rintro _ ⟨f, ⟨hf, hle1⟩, rfl⟩
    have h0_le : 0 ≤ sSup A := dobrushinDist_nonneg μ ν
    by_cases hfc : f ∈ constFunctions (∀ s, X s)
    · rcases hfc with ⟨c, rfl⟩; simpa [I] using h0_le
    · have hmem : f ∈ dobrushinSmooth \ constFunctions (∀ s, X s) := ⟨hf, hfc⟩
      have hr_pos : 0 < (dobrushinSeminorm f).toReal :=
        ((mem_dobrushinSmooth_diff_constFunctions_iff hdiam).mp hmem).2
      have hr_le1 : (dobrushinSeminorm f).toReal ≤ 1 :=
        ENNReal.toReal_mono ENNReal.one_ne_top hle1
      have hmul : I f ≤ (dobrushinSeminorm f).toReal * sSup A := by
        have h1 := (div_le_iff₀ hr_pos).mp (le_csSup hA_bdd (mem_image_of_mem _ hmem))
        linarith
      calc
        I f ≤ (dobrushinSeminorm f).toReal * sSup A := hmul
        _ ≤ 1 * sSup A := mul_le_mul_of_nonneg_right hr_le1 h0_le
        _ = sSup A := one_mul _

/-- `dobrushinDist μ ν` is the least upper bound of
$\{\mu(f) - \nu(f) : f \in \mathcal{F},\; \|f\| \le 1\}$. -/
theorem isLUB_dobrushinDist_unitBall
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (μ ν : ProbabilityMeasure (∀ s, X s)) :
    IsLUB ((fun f ↦ ∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure) ''
      {f ∈ dobrushinSmooth | dobrushinSeminorm f ≤ 1}) (dobrushinDist μ ν) := by
  rw [dobrushinDist_eq_sSup_unitBall hdiam μ ν]
  exact isLUB_csSup (nonempty_image_unitBall_dobrushinSmooth μ ν)
    (bddAbove_image_unitBall_dobrushinSmooth hdiam μ ν)

/-- Under uniformly bounded site diameters, the outer image set
$\{\sup_{f \in F_e} (\mu(f) - \nu(f)) : e \in E\}$ is bounded above. -/
theorem bddAbove_image_sSup_weightedLipschitzSet
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (μ ν : ProbabilityMeasure (∀ s, X s)) :
    BddAbove ((fun e ↦ sSup ((fun f ↦ ∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure) ''
      weightedLipschitzSet e)) '' dobrushinSimplex S) := by
  refine ⟨(⨆ s : S, Metric.ediam (Set.univ : Set (X s))).toReal, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  refine csSup_le (nonempty_image_weightedLipschitzSet he μ ν) ?_
  rintro _ ⟨f, hf, rfl⟩
  exact integral_sub_integral_le_toReal_iSup_ediam_of_mem_weightedLipschitzSet hdiam he hf μ ν

/-- Iterated supremum representation of the Dobrushin distance over $e \in E$ and $f \in F_e$:
$D(\mu, \nu) = \sup_{e \in E} \sup_{f \in F_e} (\mu(f) - \nu(f))$. -/
theorem dobrushinDist_eq_sSup_weightedLipschitzSet
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (μ ν : ProbabilityMeasure (∀ s, X s)) :
    dobrushinDist μ ν =
      sSup ((fun e ↦ sSup ((fun f ↦ ∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure) ''
        weightedLipschitzSet e)) '' dobrushinSimplex S) := by
  set I : ((∀ s, X s) → ℝ) → ℝ := fun f ↦ ∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure
  have hunit_ne := nonempty_image_unitBall_dobrushinSmooth μ ν
  have hunit_bdd := bddAbove_image_unitBall_dobrushinSmooth hdiam μ ν
  rw [dobrushinDist_eq_sSup_unitBall hdiam μ ν]
  have heq := dobrushinSmooth_unitBall_eq_biUnion (X := X) hdiam
  refine le_antisymm (csSup_le hunit_ne ?_)
    (csSup_le (nonempty_image_sSup_weightedLipschitzSet μ ν) ?_)
  · rintro _ ⟨f, hf, rfl⟩
    rw [heq] at hf; rcases mem_iUnion₂.mp hf with ⟨e, he, hfe⟩
    exact (le_csSup (bddAbove_image_weightedLipschitzSet hdiam he μ ν)
      (mem_image_of_mem I hfe)).trans
      (le_csSup (bddAbove_image_sSup_weightedLipschitzSet hdiam μ ν) (mem_image_of_mem _ he))
  · rintro _ ⟨e, he, rfl⟩
    refine csSup_le (nonempty_image_weightedLipschitzSet he μ ν) ?_
    rintro _ ⟨f, hfe, rfl⟩
    have hf : f ∈ {g ∈ dobrushinSmooth (X := X) | dobrushinSeminorm g ≤ 1} := by
      rw [heq]; exact mem_iUnion₂.mpr ⟨e, he, hfe⟩
    exact le_csSup hunit_bdd (mem_image_of_mem I hf)

/-- `dobrushinDist μ ν` is the least upper bound of
$\{\sup_{f \in F_e} (\mu(f) - \nu(f)) : e \in E\}$. -/
theorem isLUB_dobrushinDist_weightedLipschitzSet
    (hdiam : (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤)
    (μ ν : ProbabilityMeasure (∀ s, X s)) :
    IsLUB ((fun e ↦ sSup ((fun f ↦ ∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure) ''
      weightedLipschitzSet e)) '' dobrushinSimplex S) (dobrushinDist μ ν) := by
  rw [dobrushinDist_eq_sSup_weightedLipschitzSet hdiam μ ν]
  exact isLUB_csSup (nonempty_image_sSup_weightedLipschitzSet μ ν)
    (bddAbove_image_sSup_weightedLipschitzSet hdiam μ ν)

end HomogeneityAndEqD2

end Papers.arxiv_2104_08365
