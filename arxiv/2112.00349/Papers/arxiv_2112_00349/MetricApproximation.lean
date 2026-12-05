module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Ciesielski, Grzegorz Lewicki,
   "Admissibility of Frechet spaces", arXiv:2112.00349, https://arxiv.org/abs/2112.00349.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.Equimeasurable
public import PaperLib.MeasureTheory.Function.MaximalRearrangement
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import TauCeti.Analysis.Normed.Module.ApproximationProperty.Basic
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport

/-!
# Metric Approximation Property for Symmetric Banach Function Spaces

This module formalizes the function-space foundations and main theorem of Section 5 ("metric
approximation property") of Maciej Ciesielski and Grzegorz Lewicki, *Admissibility of Fréchet
spaces* (`arXiv:2112.00349v1`), under standard Lean axioms.

On $I = [0, \alpha)$ equipped with Lebesgue measure for $\alpha = 1$ or $\alpha = \infty$, we
define Banach function spaces (Köthe spaces), points of order continuity, order continuous norms,
the Fatou property, distribution functions, decreasing rearrangements $x^*$, maximal rearrangements
$x^{**}$, equimeasurability, symmetric spaces, fundamental functions $\phi_E$,
Hardy–Littlewood–Pólya submajorization $\prec$, and $K$-monotonicity, and prove that every order
continuous symmetric Banach function space on $I$ possesses the metric approximation property.

## Main declarations

* `Papers.«arxiv-2112.00349».IntervalEndpoint`: endpoint tag (`one` or `top`) for $I = [0, \alpha)$.
* `Papers.«arxiv-2112.00349».BanachFunctionSpace`, `Papers.«arxiv-2112.00349».IsOrderContinuous`,
  `Papers.«arxiv-2112.00349».HasFatouProperty`, `Papers.«arxiv-2112.00349».IsSymmetricSpace`.
* `Papers.«arxiv-2112.00349».distFunc`, `Papers.«arxiv-2112.00349».decRearr`,
  `Papers.«arxiv-2112.00349».maxRearr`, `Papers.«arxiv-2112.00349».fundamentalFunc`,
  `Papers.«arxiv-2112.00349».HardyLittlewoodPolya`, `Papers.«arxiv-2112.00349».IsKMonotone`.
* `Papers.«arxiv-2112.00349».hasMetricApproximationProperty_of_isOrderContinuous`.

## Source correspondence

* Section 5 definitions (lines 898–930): `IntervalEndpoint`, `BanachFunctionSpace`,
  `IsOrderContinuousPoint`, `IsOrderContinuous`, `HasFatouProperty`, `distFunc`, `decRearr`,
  `decRearr_eq_iInf`, `maxRearr`, `decRearr_le_maxRearr`, `antitoneOn_maxRearr`,
  `AreEquimeasurable`, `IsSymmetricSpace`, `fundamentalFunc`, `HardyLittlewoodPolya`,
  `IsKMonotone`.
* Theorem 5.1 (`\label{thm:approx:1}`, lines 933–970):
  `hasMetricApproximationProperty_of_isOrderContinuous`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology MeasureTheory

namespace Papers.arxiv_2112_00349

/-! ### Interval domain $I = [0, \alpha)$ and Lebesgue measure -/

/-- Endpoint selector for the interval $I = [0, \alpha)$ with $\alpha = 1$ or $\alpha = \infty$. -/
inductive IntervalEndpoint : Type
  /-- Unit half-open interval $[0, 1)$. -/
  | one
  /-- Half-line $[0, \infty)$. -/
  | top
  deriving DecidableEq, Repr

/-- Underlying subset $[0, \alpha) \subseteq \mathbb{R}$ for an interval endpoint $\alpha$. -/
def IntervalEndpoint.set : IntervalEndpoint → Set ℝ
  | .one => Set.Ico 0 1
  | .top => Set.Ici 0

@[simp, grind =] theorem IntervalEndpoint.set_one : IntervalEndpoint.one.set = Set.Ico 0 1 := by rfl
@[simp, grind =] theorem IntervalEndpoint.set_top : IntervalEndpoint.top.set = Set.Ici 0 := by rfl

/-- The interval $I = [0, \alpha)$ is Borel measurable in $\mathbb{R}$. -/
theorem IntervalEndpoint.measurableSet_set (α : IntervalEndpoint) : MeasurableSet α.set := by
  cases α <;> [exact measurableSet_Ico; exact measurableSet_Ici]

/-- Every point of $I = [0, \alpha)$ is nonnegative. -/
theorem IntervalEndpoint.set_subset_Ici (α : IntervalEndpoint) : α.set ⊆ Set.Ici 0 := by
  cases α <;> [exact Set.Ico_subset_Ici_self; exact Subset.rfl]

/-- Carrier subtype of points in $I = [0, \alpha)$. -/
abbrev IntervalEndpoint.Elem (α : IntervalEndpoint) : Type := ↥α.set

/-- Lebesgue measure restricted to the subtype $I = [0, \alpha)$. -/
noncomputable def IntervalEndpoint.measure (α : IntervalEndpoint) : Measure α.Elem :=
  Measure.comap Subtype.val volume

theorem IntervalEndpoint.measure_def (α : IntervalEndpoint) :
    α.measure = Measure.comap Subtype.val volume := by rfl

@[simp, grind =] theorem IntervalEndpoint.measure_apply (α : IntervalEndpoint) (s : Set α.Elem) :
    α.measure s = volume ((Subtype.val '' s) : Set ℝ) :=
  comap_subtype_coe_apply α.measurableSet_set volume s

/-- Pushforward of `α.measure` along the subtype inclusion is `volume.restrict α.set`. -/
theorem IntervalEndpoint.map_subtype_measure (α : IntervalEndpoint) :
    α.measure.map Subtype.val = volume.restrict α.set :=
  map_comap_subtype_coe α.measurableSet_set volume

/-- Preimage of $(-\infty, r)$ in $I = [0, \alpha)$ has finite Lebesgue measure. -/
theorem IntervalEndpoint.measure_preimage_Iio_lt_top (α : IntervalEndpoint) (r : ℝ) :
    α.measure (Subtype.val ⁻¹' Set.Iio r) < ⊤ := by
  rw [α.measure_apply]; refine (measure_mono (t := Set.Ico 0 r) ?_).trans_lt measure_Ico_lt_top
  rintro _ ⟨x, hx, rfl⟩; exact ⟨α.set_subset_Ici x.2, (mem_preimage.mp hx : (x : ℝ) < r)⟩

/-- Preimage of $(0, r)$ in $I = [0, \alpha)$ has finite Lebesgue measure. -/
theorem IntervalEndpoint.measure_preimage_Ioo_lt_top (α : IntervalEndpoint) (r : ℝ) :
    α.measure (Subtype.val ⁻¹' Set.Ioo 0 r) < ⊤ :=
  (measure_mono (Set.preimage_mono Set.Ioo_subset_Iio_self)).trans_lt
    (α.measure_preimage_Iio_lt_top r)

/-- Lebesgue measure on $I = [0, \alpha)$ is $\sigma$-finite. -/
instance IntervalEndpoint.instSigmaFinite (α : IntervalEndpoint) : SigmaFinite α.measure :=
  ⟨⟨{ set := fun n : ℕ ↦ Subtype.val ⁻¹' Set.Iio ((n : ℝ) + 1)
      set_mem := fun _ ↦ trivial
      finite := fun n ↦ α.measure_preimage_Iio_lt_top ((n : ℝ) + 1)
      spanning := by
        ext x; simp only [mem_iUnion, mem_preimage, mem_Iio, mem_univ, iff_true]
        exact exists_nat_gt ((x : ℝ) - 1) |>.imp fun n hn ↦ by linarith }⟩⟩

/-- Lebesgue measure on $I = [0, \alpha)$ has null singletons (is atomless). -/
instance IntervalEndpoint.instNullSingletonClass (α : IntervalEndpoint) :
    NullSingletonClass α.measure where
  measure_singleton _ := by rw [α.measure_apply, Set.image_singleton, measure_singleton]

/-- Preimage of $[0, 1/2)$ in $I = [0, \alpha)$ has Lebesgue measure $1/2$. -/
theorem IntervalEndpoint.measure_preimage_Ico_half (α : IntervalEndpoint) :
    α.measure (Subtype.val ⁻¹' Set.Ico (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 2) := by
  have hsub : Set.Ico (0 : ℝ) (1 / 2) ⊆ α.set := by
    cases α <;> [exact Set.Ico_subset_Ico_right (by norm_num); exact Set.Ico_subset_Ici_self]
  rw [α.measure_apply, Subtype.image_preimage_coe, Set.inter_eq_right.mpr hsub, Real.volume_Ico,
    sub_zero]

/-- Total Lebesgue measure of $I = [0, \alpha)$ is nonzero. -/
theorem IntervalEndpoint.measure_univ_ne_zero (α : IntervalEndpoint) :
    α.measure Set.univ ≠ 0 :=
  ((by rw [α.measure_preimage_Ico_half]; norm_num :
    0 < α.measure (Subtype.val ⁻¹' Set.Ico (0 : ℝ) (1 / 2))).trans_le
      (measure_mono (subset_univ _))).ne'

/-- Atomless subset-of-prescribed-measure property for `α.measure`. -/
theorem IntervalEndpoint.exists_subset_measure_eq (α : IntervalEndpoint) {s : Set α.Elem}
    (hs : MeasurableSet s) (hfin : α.measure s ≠ ⊤) {a : ℝ≥0∞} (ha : a ≤ α.measure s) :
    ∃ t ⊆ s, MeasurableSet t ∧ α.measure t = a := by
  rw [α.measure_apply] at hfin ha
  obtain ⟨u, hus, hum, hua⟩ := Measure.exists_subset_measure_eq_of_nullSingleton
    (volume : Measure ℝ)
    ((MeasurableEmbedding.subtype_coe α.measurableSet_set).measurableSet_image.mpr hs) hfin ha
  refine ⟨Subtype.val ⁻¹' u, fun x hx ↦ ?_, measurable_subtype_coe hum, ?_⟩
  · obtain ⟨y, hys, hyx⟩ := hus hx; exact Subtype.val_injective hyx ▸ hys
  · rw [α.measure_apply, Subtype.image_preimage_coe,
      Set.inter_eq_right.mpr (hus.trans (Subtype.coe_image_subset α.set s)), hua]

/-! ### Banach function spaces, order continuity, and the Fatou property -/

/-- A Banach function space (Köthe space) on $I = [0, \alpha)$: a complete real normed space
embedded injectively into $L^0(I)$ satisfying the lattice ideal property and possessing an almost
everywhere strictly positive element. -/
class BanachFunctionSpace (α : IntervalEndpoint) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] where
  /-- Linear embedding of $E$ into equivalence classes of measurable real functions on $I$. -/
  toL0 : E →ₗ[ℝ] (α.Elem →ₘ[α.measure] ℝ)
  /-- Injectivity of the embedding into $L^0(I)$. -/
  toL0_injective : Function.Injective toL0
  /-- Lattice ideal property: any $f \in L^0(I)$ dominated almost everywhere in absolute value by
  an element $y \in E$ belongs to $E$ with norm at most $\|y\|_E$. -/
  ideal : ∀ (f : α.Elem →ₘ[α.measure] ℝ) (y : E),
    (∀ᵐ t ∂α.measure, |f t| ≤ |toL0 y t|) → ∃ x : E, toL0 x = f ∧ ‖x‖ ≤ ‖y‖
  /-- Existence of an almost everywhere strictly positive function in $E$. -/
  exists_strictly_pos : ∃ u : E, ∀ᵐ t ∂α.measure, 0 < toL0 u t

section BanachFunctionSpaceAPI

variable {α : IntervalEndpoint} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [BanachFunctionSpace α E]

/-- Lattice norm monotonicity in a Banach function space. -/
theorem BanachFunctionSpace.norm_le_of_abs_le_ae {x y : E}
    (h : ∀ᵐ t ∂α.measure, |toL0 x t| ≤ |toL0 y t|) : ‖x‖ ≤ ‖y‖ := by
  obtain ⟨x', hx', hnorm⟩ := BanachFunctionSpace.ideal (toL0 x) y h
  rwa [BanachFunctionSpace.toL0_injective hx'] at hnorm

private theorem absElem_exists (x : E) :
    ∃ z : E, BanachFunctionSpace.toL0 z = |BanachFunctionSpace.toL0 (α := α) x| ∧ ‖z‖ ≤ ‖x‖ :=
  BanachFunctionSpace.ideal |BanachFunctionSpace.toL0 (α := α) x| x (by
    filter_upwards [AEEqFun.coeFn_abs (BanachFunctionSpace.toL0 (α := α) x)] with t ht
    rw [ht, abs_abs])

/-- Modulus $|x| \in E$ of an element $x$ in a Banach function space. -/
noncomputable def BanachFunctionSpace.abs (x : E) : E := (absElem_exists (α := α) x).choose

@[simp, grind =] theorem BanachFunctionSpace.toL0_abs (x : E) :
    toL0 (BanachFunctionSpace.abs (α := α) x) = |toL0 (α := α) x| :=
  (absElem_exists (α := α) x).choose_spec.1

@[simp, grind =] theorem BanachFunctionSpace.norm_abs (x : E) :
    ‖BanachFunctionSpace.abs (α := α) x‖ = ‖x‖ :=
  le_antisymm (absElem_exists (α := α) x).choose_spec.2 <| norm_le_of_abs_le_ae (α := α) <| by
    filter_upwards [AEEqFun.coeFn_abs (toL0 (α := α) x)] with t ht; rw [toL0_abs, ht, abs_abs]

variable (α) in
/-- An element $x \in E$ is a point of order continuity if every nonnegative sequence in $E$
dominated almost everywhere by $|x|$ and converging almost everywhere to $0$ converges to $0$ in
norm. -/
def IsOrderContinuousPoint (x : E) : Prop :=
  ∀ xn : ℕ → E,
    (∀ n, ∀ᵐ t ∂α.measure, 0 ≤ BanachFunctionSpace.toL0 (xn n) t ∧
      BanachFunctionSpace.toL0 (xn n) t ≤ |BanachFunctionSpace.toL0 x t|) →
    (∀ᵐ t ∂α.measure, Tendsto (fun n ↦ BanachFunctionSpace.toL0 (xn n) t) atTop (𝓝 0)) →
    Tendsto (fun n ↦ ‖xn n‖) atTop (𝓝 0)

theorem isOrderContinuousPoint_def (x : E) : IsOrderContinuousPoint α x ↔
    ∀ xn : ℕ → E,
      (∀ n, ∀ᵐ t ∂α.measure, 0 ≤ BanachFunctionSpace.toL0 (xn n) t ∧
        BanachFunctionSpace.toL0 (xn n) t ≤ |BanachFunctionSpace.toL0 x t|) →
      (∀ᵐ t ∂α.measure, Tendsto (fun n ↦ BanachFunctionSpace.toL0 (xn n) t) atTop (𝓝 0)) →
      Tendsto (fun n ↦ ‖xn n‖) atTop (𝓝 0) := Iff.rfl

variable (α E) in
/-- A Banach function space $E$ is order continuous ($E \in (\mathrm{OC})$) if every element of
$E$ is a point of order continuity. -/
def IsOrderContinuous : Prop := ∀ x : E, IsOrderContinuousPoint α x

theorem isOrderContinuous_def : IsOrderContinuous α E ↔ ∀ x : E, IsOrderContinuousPoint α x :=
  Iff.rfl

/-- Dominated almost everywhere convergence implies norm convergence in an order continuous Banach
function space. -/
theorem IsOrderContinuous.tendsto_of_ae_tendsto (hOC : IsOrderContinuous α E) {x y : E} {xn : ℕ → E}
    (hdom : ∀ n, ∀ᵐ t ∂α.measure,
      |BanachFunctionSpace.toL0 (xn n) t| ≤ |BanachFunctionSpace.toL0 y t|)
    (hlim : ∀ᵐ t ∂α.measure, Tendsto (fun n ↦ BanachFunctionSpace.toL0 (xn n) t) atTop
      (𝓝 (BanachFunctionSpace.toL0 x t))) : Tendsto xn atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let b : E := BanachFunctionSpace.abs (α := α) y + BanachFunctionSpace.abs (α := α) x
  let dn (n : ℕ) : E := BanachFunctionSpace.abs (α := α) (xn n - x)
  rw [show (fun n ↦ ‖xn n - x‖) = fun n ↦ ‖dn n‖ from
    funext fun n ↦ (BanachFunctionSpace.norm_abs (α := α) (xn n - x)).symm]
  have hsub (n : ℕ) : ⇑(BanachFunctionSpace.toL0 (α := α) (xn n - x)) =ᵐ[α.measure]
      ⇑(BanachFunctionSpace.toL0 (xn n)) - ⇑(BanachFunctionSpace.toL0 x) := by
    rw [map_sub]; exact AEEqFun.coeFn_sub _ _
  refine hOC b dn (fun n ↦ ?_) ?_
  · have hb : ⇑(BanachFunctionSpace.toL0 (α := α) b) =ᵐ[α.measure]
        ⇑|BanachFunctionSpace.toL0 (α := α) y| + ⇑|BanachFunctionSpace.toL0 (α := α) x| := by
      simpa only [b, map_add, BanachFunctionSpace.toL0_abs] using AEEqFun.coeFn_add _ _
    filter_upwards [hdom n, hsub n, hb,
      AEEqFun.coeFn_abs (BanachFunctionSpace.toL0 (α := α) (xn n - x)),
      AEEqFun.coeFn_abs (BanachFunctionSpace.toL0 (α := α) y),
      AEEqFun.coeFn_abs (BanachFunctionSpace.toL0 (α := α) x)] with t hdt hst hbt hd_a hy_a hx_a
    change 0 ≤ BanachFunctionSpace.toL0 (BanachFunctionSpace.abs (α := α) (xn n - x)) t ∧
      BanachFunctionSpace.toL0 (BanachFunctionSpace.abs (α := α) (xn n - x)) t ≤
        |BanachFunctionSpace.toL0 b t|
    rw [BanachFunctionSpace.toL0_abs, hd_a, hst, Pi.sub_apply, hbt, Pi.add_apply, hy_a, hx_a,
      abs_of_nonneg (add_nonneg (abs_nonneg (BanachFunctionSpace.toL0 (α := α) y t))
        (abs_nonneg (BanachFunctionSpace.toL0 (α := α) x t)))]
    exact ⟨abs_nonneg _, (abs_sub _ _).trans (add_le_add hdt le_rfl)⟩
  · filter_upwards [hlim, ae_all_iff.mpr hsub,
      ae_all_iff.mpr fun n ↦ AEEqFun.coeFn_abs (BanachFunctionSpace.toL0 (α := α) (xn n - x))]
      with t ht hst hd_abs
    rw [show (fun n ↦ BanachFunctionSpace.toL0 (α := α) (dn n) t) = fun n ↦
        |BanachFunctionSpace.toL0 (α := α) (xn n) t - BanachFunctionSpace.toL0 (α := α) x t| from
      funext fun n ↦ by
        change BanachFunctionSpace.toL0 (BanachFunctionSpace.abs (α := α) (xn n - x)) t = _
        rw [BanachFunctionSpace.toL0_abs, hd_abs n, hst n, Pi.sub_apply]]
    simpa using (ht.sub (tendsto_const_nhds (x := BanachFunctionSpace.toL0 (α := α) x t))).abs

variable (α E) in
/-- The Fatou property for a Banach function space $E$: every norm-bounded almost everywhere
increasing nonnegative sequence in $E$ converging almost everywhere to $f \in L^0(I)$ has $f \in E$
and $\|x_n\|_E \to \|x\|_E$. -/
def HasFatouProperty : Prop :=
  ∀ (xn : ℕ → E) (f : α.Elem →ₘ[α.measure] ℝ),
    (∀ n, ∀ᵐ t ∂α.measure, 0 ≤ BanachFunctionSpace.toL0 (xn n) t) →
    (∀ n, ∀ᵐ t ∂α.measure,
      BanachFunctionSpace.toL0 (xn n) t ≤ BanachFunctionSpace.toL0 (xn (n + 1)) t) →
    BddAbove (Set.range fun n ↦ ‖xn n‖) →
    (∀ᵐ t ∂α.measure, Tendsto (fun n ↦ BanachFunctionSpace.toL0 (xn n) t) atTop (𝓝 (f t))) →
    ∃ x : E, BanachFunctionSpace.toL0 x = f ∧ Tendsto (fun n ↦ ‖xn n‖) atTop (𝓝 ‖x‖)

theorem hasFatouProperty_def : HasFatouProperty α E ↔
    ∀ (xn : ℕ → E) (f : α.Elem →ₘ[α.measure] ℝ),
      (∀ n, ∀ᵐ t ∂α.measure, 0 ≤ BanachFunctionSpace.toL0 (xn n) t) →
      (∀ n, ∀ᵐ t ∂α.measure,
        BanachFunctionSpace.toL0 (xn n) t ≤ BanachFunctionSpace.toL0 (xn (n + 1)) t) →
      BddAbove (Set.range fun n ↦ ‖xn n‖) →
      (∀ᵐ t ∂α.measure, Tendsto (fun n ↦ BanachFunctionSpace.toL0 (xn n) t) atTop (𝓝 (f t))) →
      ∃ x : E, BanachFunctionSpace.toL0 x = f ∧ Tendsto (fun n ↦ ‖xn n‖) atTop (𝓝 ‖x‖) := Iff.rfl

end BanachFunctionSpaceAPI

/-! ### Distribution function, decreasing rearrangement, maximal function, and symmetric spaces -/

/-- Distribution function $d_f(\lambda) = \mu\{s \in [0, \alpha) : |f(s)| > \lambda\}$ of an
element $f \in L^0(I)$. -/
noncomputable def distFunc (α : IntervalEndpoint) (f : α.Elem →ₘ[α.measure] ℝ) (lam : ℝ) : ℝ≥0∞ :=
  α.measure {t | lam < |f t|}

theorem distFunc_def (α : IntervalEndpoint) (f : α.Elem →ₘ[α.measure] ℝ) (lam : ℝ) :
    distFunc α f lam = α.measure {t | lam < |f t|} := by rfl

private theorem distFunc_mk (α : IntervalEndpoint) {g : α.Elem → ℝ}
    (hg : AEStronglyMeasurable g α.measure) (lam : ℝ) :
    distFunc α (AEEqFun.mk g hg) lam = α.measure {t | lam < |g t|} :=
  measure_congr (by filter_upwards [AEEqFun.coeFn_mk g hg] with t ht; simp [ht])

/-- Decreasing rearrangement $f^*(t)$ of an element $f \in L^0(I)$ with respect to Lebesgue measure
on $I = [0, \alpha)$. -/
noncomputable def decRearr (α : IntervalEndpoint) (f : α.Elem →ₘ[α.measure] ℝ) (t : ℝ) : ℝ≥0∞ :=
  α.measure.decreasingRearrangement (‖f ·‖ₑ) t

theorem decRearr_def (α : IntervalEndpoint) (f : α.Elem →ₘ[α.measure] ℝ) (t : ℝ) :
    decRearr α f t = α.measure.decreasingRearrangement (‖f ·‖ₑ) t := by rfl

/-- The decreasing rearrangement equals $\inf\{\lambda > 0 : d_f(\lambda) \le t\}$. -/
theorem decRearr_eq_iInf (α : IntervalEndpoint) (f : α.Elem →ₘ[α.measure] ℝ) (t : ℝ) :
    decRearr α f t =
      ⨅ (lam : ℝ) (_ : 0 < lam) (_ : distFunc α f lam ≤ ENNReal.ofReal t), ENNReal.ofReal lam := by
  apply le_antisymm
  · refine le_iInf fun lam ↦ le_iInf fun hlam ↦ le_iInf fun hdist ↦ ?_
    rw [decRearr_def, Measure.decreasingRearrangement_le_iff,
      show {s : α.Elem | ENNReal.ofReal lam < ‖f s‖ₑ} = {s | lam < |f s|} by
        ext s
        simp [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam.le]]
    exact hdist
  · rcases eq_or_ne (decRearr α f t) ⊤ with htop | htop
    · simp [htop]
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      let lam : ℝ := (decRearr α f t).toReal + (ε : ℝ)
      have hlam : 0 < lam := by positivity
      have hcle : decRearr α f t ≤ ENNReal.ofReal lam := ENNReal.ofReal_toReal htop ▸
        ENNReal.ofReal_le_ofReal (by linarith [NNReal.coe_nonneg ε])
      have hdist : distFunc α f lam ≤ ENNReal.ofReal t := by
        simpa [distFunc_def, Set.mem_ofPred_eq, Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam.le] using
          (α.measure.decreasingRearrangement_le_iff).mp hcle
      refine iInf_le_of_le lam (iInf_le_of_le hlam (iInf_le_of_le hdist ?_))
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg ε),
        ENNReal.ofReal_toReal htop, ENNReal.ofReal_coe_nnreal]

/-- Maximal function $f^{**}(t) = \frac{1}{t}\int_0^t f^*(s)\,ds$ ($t > 0$) of the decreasing
rearrangement, backed by `MeasureTheory.Measure.maximalRearrangement`. -/
noncomputable def maxRearr (α : IntervalEndpoint) (f : α.Elem →ₘ[α.measure] ℝ) (t : ℝ) : ℝ≥0∞ :=
  α.measure.maximalRearrangement (‖f ·‖ₑ) t

theorem maxRearr_def (α : IntervalEndpoint) (f : α.Elem →ₘ[α.measure] ℝ) (t : ℝ) :
    maxRearr α f t = α.measure.maximalRearrangement (‖f ·‖ₑ) t := by rfl

/-- Evaluation of `maxRearr` for `t > 0`. -/
theorem maxRearr_of_pos (α : IntervalEndpoint) (f : α.Elem →ₘ[α.measure] ℝ) {t : ℝ}
    (ht : 0 < t) :
    maxRearr α f t = (ENNReal.ofReal t)⁻¹ * ∫⁻ s in Set.Ioc 0 t, decRearr α f s :=
  α.measure.maximalRearrangement_of_pos (‖f ·‖ₑ) ht

/-- Pointwise domination $f^*(t) \le f^{**}(t)$. -/
theorem decRearr_le_maxRearr (α : IntervalEndpoint) (f : α.Elem →ₘ[α.measure] ℝ) (t : ℝ) :
    decRearr α f t ≤ maxRearr α f t :=
  α.measure.decreasingRearrangement_le_maximalRearrangement (‖f ·‖ₑ) t

/-- The maximal rearrangement $f^{**}$ is nonincreasing on $(0, \infty)$. -/
theorem antitoneOn_maxRearr (α : IntervalEndpoint) (f : α.Elem →ₘ[α.measure] ℝ) :
    AntitoneOn (maxRearr α f) (Set.Ioi 0) :=
  (α.measure.antitone_maximalRearrangement (‖f ·‖ₑ)).antitoneOn _

/-- Equimeasurability ($f \sim g$) of two functions in $L^0(I)$, backed by
`MeasureTheory.EquimeasurableENorm`. -/
def AreEquimeasurable (α : IntervalEndpoint) (f g : α.Elem →ₘ[α.measure] ℝ) : Prop :=
  EquimeasurableENorm (f : α.Elem → ℝ) α.measure (g : α.Elem → ℝ) α.measure

theorem areEquimeasurable_def (α : IntervalEndpoint) (f g : α.Elem →ₘ[α.measure] ℝ) :
    AreEquimeasurable α f g ↔
      EquimeasurableENorm (f : α.Elem → ℝ) α.measure (g : α.Elem → ℝ) α.measure := Iff.rfl

/-- Characterization of `AreEquimeasurable` via equality of distribution functions for
$\lambda \ge 0$. -/
theorem areEquimeasurable_iff_distFunc (α : IntervalEndpoint) (f g : α.Elem →ₘ[α.measure] ℝ) :
    AreEquimeasurable α f g ↔ ∀ lam ≥ (0 : ℝ), distFunc α f lam = distFunc α g lam := by
  rw [areEquimeasurable_def, equimeasurableENorm_iff]
  constructor
  · intro h lam hlam
    simpa [distFunc_def, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam] using h (ENNReal.ofReal lam)
  · intro h c
    rcases eq_or_ne c ⊤ with rfl | hc
    · have hemp (u : α.Elem →ₘ[α.measure] ℝ) : {x : α.Elem | ⊤ < ‖u x‖ₑ} = ∅ := by
        ext x; simp
      rw [hemp, hemp]
    · have hset (u : α.Elem →ₘ[α.measure] ℝ) :
          {x : α.Elem | c < ‖u x‖ₑ} = {x | c.toReal < |u x|} := by
        ext x
        simp only [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
        conv_lhs => rw [← ENNReal.ofReal_toReal hc]
        exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg
      rw [hset f, hset g]
      exact h c.toReal ENNReal.toReal_nonneg

/-- Equimeasurable functions in $L^0(I)$ have identical decreasing rearrangements. -/
theorem AreEquimeasurable.decRearr_eq {α : IntervalEndpoint} {f g : α.Elem →ₘ[α.measure] ℝ}
    (h : AreEquimeasurable α f g) : decRearr α f = decRearr α g :=
  h.decreasingRearrangement_enorm_eq

/-- A Banach function space $E$ on $I = [0, \alpha)$ is symmetric (rearrangement-invariant) if
equimeasurability with an element of $E$ preserves membership and norm. -/
class IsSymmetricSpace (α : IntervalEndpoint) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E] : Prop where
  /-- Any $f \in L^0(I)$ equimeasurable with $y \in E$ belongs to $E$ with $\|x\|_E = \|y\|_E$. -/
  mem_and_norm_eq_of_equimeasurable :
    ∀ (f : α.Elem →ₘ[α.measure] ℝ) (y : E),
      AreEquimeasurable α f (BanachFunctionSpace.toL0 y) →
        ∃ x : E, BanachFunctionSpace.toL0 x = f ∧ ‖x‖ = ‖y‖

/-- Membership in $L^1(I) + L^\infty(I)$ for an element of $L^0(I)$. -/
def MemL1AddLInfty (α : IntervalEndpoint) (f : α.Elem →ₘ[α.measure] ℝ) : Prop :=
  ∃ (f₀ f₁ : α.Elem → ℝ), (⇑f =ᵐ[α.measure] f₀ + f₁) ∧ MemLp f₀ 1 α.measure ∧ MemLp f₁ ⊤ α.measure

theorem memL1AddLInfty_def (α : IntervalEndpoint) (f : α.Elem →ₘ[α.measure] ℝ) :
    MemL1AddLInfty α f ↔ ∃ (f₀ f₁ : α.Elem → ℝ), (⇑f =ᵐ[α.measure] f₀ + f₁) ∧
      MemLp f₀ 1 α.measure ∧ MemLp f₁ ⊤ α.measure := Iff.rfl

/-- Hardy–Littlewood–Pólya submajorization relation $f \prec g$, backed by
`MeasureTheory.Submajorizes`. -/
def HardyLittlewoodPolya (α : IntervalEndpoint) (f g : α.Elem →ₘ[α.measure] ℝ) : Prop :=
  Submajorizes (‖f ·‖ₑ) α.measure (‖g ·‖ₑ) α.measure

theorem hardyLittlewoodPolya_def (α : IntervalEndpoint) (f g : α.Elem →ₘ[α.measure] ℝ) :
    HardyLittlewoodPolya α f g ↔
      Submajorizes (‖f ·‖ₑ) α.measure (‖g ·‖ₑ) α.measure := Iff.rfl

/-- Characterization of `HardyLittlewoodPolya` via $f^{**}(t) \le g^{**}(t)$ for all $t > 0$. -/
theorem hardyLittlewoodPolya_iff_maxRearr (α : IntervalEndpoint) (f g : α.Elem →ₘ[α.measure] ℝ) :
    HardyLittlewoodPolya α f g ↔ ∀ t > (0 : ℝ), maxRearr α f t ≤ maxRearr α g t :=
  submajorizes_iff_maximalRearrangement_le

/-- $K$-monotonicity ($E \in (\mathrm{KM})$) of a symmetric Banach function space $E$: whenever
$f \in L^1(I) + L^\infty(I)$ and $y \in E$ satisfy $f \prec y$, $f$ belongs to $E$ with
$\|x\|_E \le \|y\|_E$. -/
def IsKMonotone (α : IntervalEndpoint) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [BanachFunctionSpace α E] : Prop :=
  ∀ (f : α.Elem →ₘ[α.measure] ℝ) (y : E),
    MemL1AddLInfty α f → HardyLittlewoodPolya α f (BanachFunctionSpace.toL0 y) →
      ∃ x : E, BanachFunctionSpace.toL0 x = f ∧ ‖x‖ ≤ ‖y‖

theorem isKMonotone_def (α : IntervalEndpoint) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [BanachFunctionSpace α E] :
    IsKMonotone α E ↔ ∀ (f : α.Elem →ₘ[α.measure] ℝ) (y : E),
      MemL1AddLInfty α f → HardyLittlewoodPolya α f (BanachFunctionSpace.toL0 y) →
        ∃ x : E, BanachFunctionSpace.toL0 x = f ∧ ‖x‖ ≤ ‖y‖ := Iff.rfl

/-! ### Indicators of finite-measure sets and the fundamental function -/

section Indicators

variable {α : IntervalEndpoint} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [BanachFunctionSpace α E]

private noncomputable def indicatorL0 (α : IntervalEndpoint) (A : Set α.Elem)
    (hAm : MeasurableSet A) : α.Elem →ₘ[α.measure] ℝ :=
  AEEqFun.mk (A.indicator fun _ ↦ (1 : ℝ)) (aestronglyMeasurable_const.indicator hAm)

private theorem distFunc_indicatorL0 (A : Set α.Elem) (hAm : MeasurableSet A) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    distFunc α (indicatorL0 α A hAm) lam = if lam < 1 then α.measure A else 0 := by
  rw [indicatorL0, distFunc_mk]; split_ifs with h1
  · congr 1; ext t; by_cases ht : t ∈ A <;> simp [ht, h1, hlam]
  · rw [← measure_empty (μ := α.measure)]
    congr 1; ext t; by_cases ht : t ∈ A <;> simp [ht, not_lt.mp h1, hlam]

private theorem exists_pos_finite_indicator_mem :
    ∃ (B : Set α.Elem) (hBm : MeasurableSet B), 0 < α.measure B ∧ α.measure B < ⊤ ∧
      ∃ y : E, BanachFunctionSpace.toL0 y = indicatorL0 α B hBm := by
  obtain ⟨u, hu⟩ := BanachFunctionSpace.exists_strictly_pos (α := α) (E := E)
  let F (p : ℕ × ℕ) : Set α.Elem :=
    {t | (1 : ℝ) / ((p.1 : ℝ) + 1) ≤ BanachFunctionSpace.toL0 u t} ∩
      Subtype.val ⁻¹' Set.Iio ((p.2 : ℝ) + 1)
  have hFm (p : ℕ × ℕ) : MeasurableSet (F p) :=
    ((BanachFunctionSpace.toL0 u).measurable measurableSet_Ici).inter
      (measurable_subtype_coe measurableSet_Iio)
  have hcover : {t : α.Elem | 0 < BanachFunctionSpace.toL0 u t} ⊆ ⋃ p : ℕ × ℕ, F p := fun t ht ↦ by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (Set.mem_ofPred_eq.mp ht)
    obtain ⟨k, hk⟩ := exists_nat_gt (t : ℝ)
    exact mem_iUnion.mpr ⟨(m, k), hm.le, hk.trans (lt_add_one _)⟩
  have hpos_all : α.measure {t : α.Elem | 0 < BanachFunctionSpace.toL0 u t} ≠ 0 := by
    rw [measure_congr (by filter_upwards [hu] with t ht; simp [ht] :
      ({t : α.Elem | 0 < BanachFunctionSpace.toL0 u t} : Set α.Elem) =ᵐ[α.measure] Set.univ)]
    exact α.measure_univ_ne_zero
  obtain ⟨p, hp⟩ : ∃ p : ℕ × ℕ, 0 < α.measure (F p) := by
    by_contra! hzero; exact hpos_all <| measure_mono_null hcover <|
      measure_iUnion_null_iff.mpr fun p ↦ le_antisymm (hzero p) zero_le
  refine ⟨F p, hFm p, hp,
    (measure_mono inter_subset_right).trans_lt (α.measure_preimage_Iio_lt_top _), ?_⟩
  obtain ⟨x, hx, -⟩ := BanachFunctionSpace.ideal (indicatorL0 α (F p) (hFm p))
    (((p.1 : ℝ) + 1) • u) (by
      have hsmul : ⇑(BanachFunctionSpace.toL0 (((p.1 : ℝ) + 1) • u)) =ᵐ[α.measure]
          ((p.1 : ℝ) + 1) • ⇑(BanachFunctionSpace.toL0 u) := by
        rw [map_smul]; exact AEEqFun.coeFn_smul _ _
      filter_upwards [AEEqFun.coeFn_mk (F p |>.indicator fun _ ↦ (1 : ℝ))
        (aestronglyMeasurable_const.indicator (hFm p)), hsmul] with t ht hst
      rw [indicatorL0, ht, hst, Pi.smul_apply, smul_eq_mul]
      by_cases hmem : t ∈ F p
      · have hpos_den : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
        have hmul : 1 ≤ ((p.1 : ℝ) + 1) * BanachFunctionSpace.toL0 u t :=
          mul_comm (BanachFunctionSpace.toL0 u t) ((p.1 : ℝ) + 1) ▸ (div_le_iff₀ hpos_den).mp hmem.1
        rw [Set.indicator_of_mem hmem, abs_one, abs_of_nonneg (by linarith)]; exact hmul
      · rw [Set.indicator_of_notMem hmem, abs_zero, abs_mul]; positivity)
  exact ⟨x, hx⟩

variable [IsSymmetricSpace α E]

private theorem indicatorL0_mem_range_toL0 (A : Set α.Elem) (hAm : MeasurableSet A)
    (hAf : α.measure A < ⊤) : ∃ x : E, BanachFunctionSpace.toL0 x = indicatorL0 α A hAm := by
  obtain ⟨B, hBm, hBpos, hBf, yB, hyB⟩ := exists_pos_finite_indicator_mem (α := α) (E := E)
  have hsmall (C : Set α.Elem) (hCm : MeasurableSet C) (hCB : α.measure C ≤ α.measure B) :
      ∃ x : E, BanachFunctionSpace.toL0 x = indicatorL0 α C hCm := by
    obtain ⟨B', hB'sub, hB'm, hB'eq⟩ := α.exists_subset_measure_eq hBm hBf.ne hCB
    obtain ⟨yB', hyB', -⟩ := BanachFunctionSpace.ideal (indicatorL0 α B' hB'm) yB (by
      rw [hyB]; filter_upwards [AEEqFun.coeFn_mk (B'.indicator fun _ ↦ (1 : ℝ))
          (aestronglyMeasurable_const.indicator hB'm),
        AEEqFun.coeFn_mk (B.indicator fun _ ↦ (1 : ℝ))
          (aestronglyMeasurable_const.indicator hBm)] with t ht1 ht2
      rw [indicatorL0, indicatorL0, ht1, ht2]
      by_cases ht : t ∈ B' <;> [simp [ht, hB'sub ht]; simp [ht]])
    obtain ⟨xC, hxC, -⟩ := IsSymmetricSpace.mem_and_norm_eq_of_equimeasurable
      (indicatorL0 α C hCm) yB' ((areEquimeasurable_iff_distFunc α _ _).mpr fun lam hlam ↦ by
        rw [hyB', distFunc_indicatorL0 C hCm hlam, distFunc_indicatorL0 B' hB'm hlam, hB'eq])
    exact ⟨xC, hxC⟩
  have hind (n : ℕ) : ∀ (C : Set α.Elem) (hCm : MeasurableSet C),
      α.measure C ≤ n * α.measure B →
        ∃ x : E, BanachFunctionSpace.toL0 x = indicatorL0 α C hCm := by
    induction n with
    | zero =>
      intro C hCm hC0
      have h0 : α.measure C = 0 := le_antisymm (by simpa using hC0) zero_le
      refine ⟨0, ?_⟩; rw [map_zero]; apply AEEqFun.ext
      filter_upwards [AEEqFun.coeFn_zero (α := α.Elem) (β := ℝ) (μ := α.measure),
        AEEqFun.coeFn_mk (C.indicator fun _ ↦ (1 : ℝ)) (aestronglyMeasurable_const.indicator hCm),
        measure_eq_zero_iff_ae_notMem.mp h0] with t ht0 htC hnot
      rw [indicatorL0, ht0, htC, Pi.zero_apply, Set.indicator_of_notMem hnot]
    | succ n ih =>
      intro C hCm hCn
      rcases le_total (α.measure C) (α.measure B) with hle | hge
      · exact hsmall C hCm hle
      · have hCf : α.measure C ≠ ⊤ :=
          (hCn.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top hBf)).ne
        obtain ⟨C₁, hC₁sub, hC₁m, hC₁eq⟩ := α.exists_subset_measure_eq hCm hCf hge
        have hC₂m : MeasurableSet (C \ C₁) := hCm.diff hC₁m
        obtain ⟨x₁, hx₁⟩ := hsmall C₁ hC₁m hC₁eq.le
        obtain ⟨x₂, hx₂⟩ := ih (C \ C₁) hC₂m <| by
          rw [measure_sdiff hC₁sub hC₁m.nullMeasurableSet (hC₁eq ▸ hBf.ne), hC₁eq]
          exact tsub_le_iff_right.mpr (by simpa [Nat.cast_add, add_mul, one_mul] using hCn)
        refine ⟨x₁ + x₂, ?_⟩; rw [map_add, hx₁, hx₂]; apply AEEqFun.ext
        filter_upwards [AEEqFun.coeFn_add (indicatorL0 α C₁ hC₁m) (indicatorL0 α (C \ C₁) hC₂m),
          AEEqFun.coeFn_mk (C₁.indicator fun _ ↦ (1 : ℝ))
            (aestronglyMeasurable_const.indicator hC₁m),
          AEEqFun.coeFn_mk ((C \ C₁).indicator fun _ ↦ (1 : ℝ))
            (aestronglyMeasurable_const.indicator hC₂m),
          AEEqFun.coeFn_mk (C.indicator fun _ ↦ (1 : ℝ))
            (aestronglyMeasurable_const.indicator hCm)] with t hadd ht1 ht2 htC
        rw [hadd, Pi.add_apply, indicatorL0, indicatorL0, indicatorL0, ht1, ht2, htC]
        by_cases ht : t ∈ C
        · by_cases ht1' : t ∈ C₁ <;> simp [ht, ht1']
        · simp [ht, show t ∉ C₁ from fun h ↦ ht (hC₁sub h)]
  obtain ⟨N, hN⟩ := exists_nat_ge ((α.measure A).toReal / (α.measure B).toReal)
  refine hind N A hAm ?_
  rw [← ENNReal.ofReal_toReal hAf.ne, ← ENNReal.ofReal_toReal hBf.ne,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (ENNReal.toReal_pos hBpos.ne' hBf.ne)).mp hN)

variable (α E) in
/-- Element $\chi_A \in E$ representing the indicator of a finite-measure measurable set
$A \subseteq I$ in a symmetric Banach function space. -/
noncomputable def indicatorElem (A : Set α.Elem) (hAm : MeasurableSet A)
    (hAf : α.measure A < ⊤) : E := (indicatorL0_mem_range_toL0 A hAm hAf).choose

@[simp, grind =] theorem toL0_indicatorElem (A : Set α.Elem) (hAm : MeasurableSet A)
    (hAf : α.measure A < ⊤) : BanachFunctionSpace.toL0 (indicatorElem α E A hAm hAf) =
      AEEqFun.mk (A.indicator fun _ ↦ (1 : ℝ)) (aestronglyMeasurable_const.indicator hAm) :=
  (indicatorL0_mem_range_toL0 A hAm hAf).choose_spec

/-- The norm of $\chi_A$ in $E$ is strictly positive when $0 < \mu(A) < \infty$. -/
theorem norm_indicatorElem_pos {A : Set α.Elem} (hAm : MeasurableSet A)
    (hApos : 0 < α.measure A) (hAf : α.measure A < ⊤) : 0 < ‖indicatorElem α E A hAm hAf‖ := by
  rw [norm_pos_iff]; intro h0
  have hL0 := congrArg (BanachFunctionSpace.toL0 (α := α)) h0
  rw [map_zero, toL0_indicatorElem] at hL0
  refine hApos.ne' (measure_eq_zero_iff_ae_notMem.mpr ?_)
  filter_upwards [(AEEqFun.coeFn_mk _ _).symm.trans (hL0 ▸ AEEqFun.coeFn_zero)] with t ht htA
  rw [Set.indicator_of_mem htA, Pi.zero_apply] at ht; exact one_ne_zero ht

variable (α E) in
/-- Fundamental function $\phi_E(t) = \|\chi_{(0, t)}\|_E$ of a symmetric Banach function space $E$
on $I = [0, \alpha)$. -/
noncomputable def fundamentalFunc (t : ℝ) : ℝ :=
  ‖indicatorElem α E (Subtype.val ⁻¹' Set.Ioo 0 t)
    (measurable_subtype_coe measurableSet_Ioo) (α.measure_preimage_Ioo_lt_top t)‖

theorem fundamentalFunc_def (t : ℝ) : fundamentalFunc α E t =
    ‖indicatorElem α E (Subtype.val ⁻¹' Set.Ioo 0 t)
      (measurable_subtype_coe measurableSet_Ioo) (α.measure_preimage_Ioo_lt_top t)‖ := by rfl

end Indicators

/-! ### Metric approximation property for order continuous symmetric spaces -/

section MetricApproximation

open MeasureTheory.SimpleFunc

private theorem ae_eq_of_subset_sdiff_null {α : IntervalEndpoint} {s t : Set α.Elem} (hst : s ⊆ t)
    (h0 : α.measure (t \ s) = 0) : (s : Set α.Elem) =ᵐ[α.measure] t := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with x hx
  exact ⟨fun hs ↦ hst hs, fun ht ↦ by_contra fun hs ↦ hx ⟨ht, hs⟩⟩

private theorem coeFn_sum {ι : Type*} (α : IntervalEndpoint) (s : Finset ι)
    (f : ι → α.Elem →ₘ[α.measure] ℝ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[α.measure] fun t ↦ ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction with
  | empty =>
    filter_upwards [AEEqFun.coeFn_zero (α := α.Elem) (β := ℝ) (μ := α.measure)] with t ht; simp [ht]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [AEEqFun.coeFn_add (f a) (∑ i ∈ s, f i), ih] with t hadd hs
    rw [hadd, Pi.add_apply, hs, Finset.sum_insert ha]

private theorem eapprox_le {α : IntervalEndpoint} {f : α.Elem → ℝ≥0∞} (hf : Measurable f)
    (n : ℕ) (t : α.Elem) : SimpleFunc.eapprox f n t ≤ f t :=
  SimpleFunc.iSup_eapprox_apply hf t ▸ le_iSup (fun m ↦ (SimpleFunc.eapprox f m : _ → ℝ≥0∞) t) n

private noncomputable def approxSimpleFunc {α : IntervalEndpoint} (fx : α.Elem → ℝ) (n : ℕ) :
    SimpleFunc α.Elem ℝ :=
  (SimpleFunc.eapprox (fun t ↦ ENNReal.ofReal (max (fx t) 0)) n).map ENNReal.toReal -
    (SimpleFunc.eapprox (fun t ↦ ENNReal.ofReal (max (-fx t) 0)) n).map ENNReal.toReal

private theorem abs_approxSimpleFunc_le {α : IntervalEndpoint} {fx : α.Elem → ℝ}
    (hfx : Measurable fx) (n : ℕ) (t : α.Elem) : |approxSimpleFunc fx n t| ≤ |fx t| := by
  have hfp : Measurable fun s ↦ ENNReal.ofReal (max (fx s) 0) :=
    ENNReal.measurable_ofReal.comp (hfx.max measurable_const)
  have hfm : Measurable fun s ↦ ENNReal.ofReal (max (-fx s) 0) :=
    ENNReal.measurable_ofReal.comp (hfx.neg.max measurable_const)
  let gp : ℝ := ((SimpleFunc.eapprox (fun s ↦ ENNReal.ofReal (max (fx s) 0)) n) t).toReal
  let gm : ℝ := ((SimpleFunc.eapprox (fun s ↦ ENNReal.ofReal (max (-fx s) 0)) n) t).toReal
  have hp0 : 0 ≤ gp := ENNReal.toReal_nonneg
  have hm0 : 0 ≤ gm := ENNReal.toReal_nonneg
  have hple : gp ≤ max (fx t) 0 := ENNReal.toReal_ofReal (le_max_right (fx t) 0) ▸
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (eapprox_le hfp n t)
  have hmle : gm ≤ max (-fx t) 0 := ENNReal.toReal_ofReal (le_max_right (-fx t) 0) ▸
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (eapprox_le hfm n t)
  change |gp - gm| ≤ |fx t|
  rcases le_total 0 (fx t) with hpos | hneg
  · rw [le_antisymm (hmle.trans (by simp [hpos])) hm0, sub_zero, abs_of_nonneg hp0,
      abs_of_nonneg hpos]
    exact hple.trans (max_eq_left hpos).le
  · rw [le_antisymm (hple.trans (by simp [hneg])) hp0, zero_sub, abs_neg, abs_of_nonneg hm0,
      abs_of_nonpos hneg]
    exact hmle.trans (max_eq_left (neg_nonneg.mpr hneg)).le

private theorem tendsto_approxSimpleFunc {α : IntervalEndpoint} {fx : α.Elem → ℝ}
    (hfx : Measurable fx) (t : α.Elem) :
    Tendsto (fun n ↦ approxSimpleFunc fx n t) atTop (𝓝 (fx t)) := by
  have hp : Tendsto (fun n ↦ ((SimpleFunc.eapprox (fun s ↦ ENNReal.ofReal (max (fx s) 0)) n)
      t).toReal) atTop (𝓝 (max (fx t) 0)) := ENNReal.toReal_ofReal (le_max_right (fx t) 0) ▸
    (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
      (SimpleFunc.tendsto_eapprox (ENNReal.measurable_ofReal.comp (hfx.max measurable_const)) t)
  have hm : Tendsto (fun n ↦ ((SimpleFunc.eapprox (fun s ↦ ENNReal.ofReal (max (-fx s) 0)) n)
      t).toReal) atTop (𝓝 (max (-fx t) 0)) := ENNReal.toReal_ofReal (le_max_right (-fx t) 0) ▸
    (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (SimpleFunc.tendsto_eapprox
      (ENNReal.measurable_ofReal.comp (hfx.neg.max measurable_const)) t)
  simpa [approxSimpleFunc, max_zero_sub_max_neg_zero_eq_self] using hp.sub hm

private theorem exists_equal_slices (α : IntervalEndpoint) {B : Set α.Elem}
    (hBm : MeasurableSet B) (hBf : α.measure B ≠ ⊤) (m : ℕ) {δ : ℝ≥0∞} (hδ : δ ≠ ⊤)
    (hmδ : m • δ ≤ α.measure B) :
    ∃ P : Fin m → Set α.Elem, (∀ i, MeasurableSet (P i)) ∧ (∀ i, P i ⊆ B) ∧
      Pairwise (Disjoint on P) ∧ ∀ i, α.measure (P i) = δ := by
  induction m generalizing B with
  | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    have hδB : δ ≤ α.measure B :=
      le_add_self.trans ((by rw [add_nsmul, one_nsmul, nsmul_eq_mul] :
        (m : ℝ≥0∞) * δ + δ = (m + 1) • δ).trans_le hmδ)
    obtain ⟨P₀, hP₀sub, hP₀m, hP₀eq⟩ := α.exists_subset_measure_eq hBm hBf hδB
    have hmδ' : m • δ ≤ α.measure (B \ P₀) := by
      rw [measure_sdiff hP₀sub hP₀m.nullMeasurableSet (hP₀eq ▸ hδ), hP₀eq]
      exact ENNReal.le_sub_of_add_le_right hδ (by simpa only [add_nsmul, one_nsmul] using hmδ)
    obtain ⟨P', hP'm, hP'sub, hP'disj, hP'eq⟩ :=
      ih (hBm.diff hP₀m) (ne_top_of_le_ne_top hBf (measure_mono sdiff_subset)) hmδ'
    refine ⟨Fin.cons P₀ P', Fin.cases hP₀m hP'm,
      Fin.cases hP₀sub (fun i ↦ (hP'sub i).trans sdiff_subset), fun i j hij ↦ ?_,
      Fin.cases hP₀eq hP'eq⟩
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun _ ht₀ htj ↦ (hP'sub _ htj).2 ht₀
    · exact Set.disjoint_left.mpr fun _ hti ht₀ ↦ (hP'sub _ hti).2 ht₀
    · exact hP'disj fun h ↦ hij (congrArg Fin.succ h)

private theorem exists_slices_for_list (α : IntervalEndpoint) {δ : ℝ≥0∞} (hδ : δ ≠ ⊤) :
    ∀ (L : List (Set α.Elem × ℕ × ℝ)) {A : Set α.Elem} (_ : MeasurableSet A)
      (_ : α.measure A ≠ ⊤) (n : ℕ),
      (L.map (fun p ↦ p.2.1)).sum ≤ n → n • δ ≤ α.measure A →
      (∀ p ∈ L, MeasurableSet p.1 ∧ p.1 ⊆ A ∧ p.2.1 • δ ≤ α.measure p.1) →
      L.Pairwise (fun p q ↦ Disjoint p.1 q.1) →
      ∃ (C : Fin n → Set α.Elem) (v : Fin n → ℝ),
        (∀ r, MeasurableSet (C r)) ∧ (∀ r, C r ⊆ A) ∧ Pairwise (Disjoint on C) ∧
        (∀ r, α.measure (C r) = δ) ∧
        (∀ r, v r = 0 ∨ ∃ p ∈ L, v r = p.2.2 ∧ C r ⊆ p.1) ∧
        (∑ r : Fin n, v r) = (L.map (fun p ↦ (p.2.1 : ℝ) * p.2.2)).sum
  | [], _, hAm, hAf, n, _, hnδ, _, _ => by
    obtain ⟨C, hCm, hCsub, hCdisj, hCeq⟩ := exists_equal_slices α hAm hAf n hδ hnδ
    exact ⟨C, fun _ ↦ 0, hCm, hCsub, hCdisj, hCeq, fun _ ↦ Or.inl rfl, by simp⟩
  | (E₀, m, c) :: L', A, hAm, hAf, n, hsum, hnδ, hmem, hpw => by
    simp only [List.map_cons, List.sum_cons] at hsum ⊢
    have hm_le_n : m ≤ n := le_trans (Nat.le_add_right _ _) hsum
    obtain ⟨hE₀m, hE₀sub, hmδ⟩ := hmem (E₀, m, c) List.mem_cons_self
    dsimp only at hE₀m hE₀sub hmδ
    obtain ⟨F, hFE₀, hFm, hFeq⟩ :=
      α.exists_subset_measure_eq hE₀m (ne_top_of_le_ne_top hAf (measure_mono hE₀sub)) hmδ
    have hFf : α.measure F ≠ ⊤ := hFeq ▸ nsmul_eq_mul m δ ▸
      (ENNReal.mul_lt_top (ENNReal.natCast_ne_top m).lt_top hδ.lt_top).ne
    obtain ⟨C₁, hC₁m, hC₁sub, hC₁disj, hC₁eq⟩ := exists_equal_slices α hFm hFf m hδ hFeq.ge
    have hn'δ : (n - m) • δ ≤ α.measure (A \ F) := by
      rw [measure_sdiff (hFE₀.trans hE₀sub) hFm.nullMeasurableSet hFf, hFeq]
      exact ENNReal.le_sub_of_add_le_right (hFeq ▸ hFf)
        (by rwa [← add_nsmul, Nat.sub_add_cancel hm_le_n])
    obtain ⟨hpw_head, hpw_tail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨C₂, v₂, hC₂m, hC₂sub, hC₂disj, hC₂eq, hv₂, hv₂sum⟩ :=
      exists_slices_for_list α hδ L' (hAm.diff hFm)
        (ne_top_of_le_ne_top hAf (measure_mono sdiff_subset)) (n - m)
        (Nat.le_sub_of_add_le' hsum) hn'δ
        (fun p hp ↦ by
          obtain ⟨hpm, hpsub, hpδ⟩ := hmem p (List.mem_cons_of_mem _ hp)
          exact ⟨hpm, fun t ht ↦ ⟨hpsub ht,
            fun htF ↦ Set.disjoint_left.mp (hpw_head p hp) (hFE₀ htF) ht⟩, hpδ⟩) hpw_tail
    let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm_le_n))
    let C (r : Fin n) : Set α.Elem := Sum.elim C₁ C₂ (e.symm r)
    let v (r : Fin n) : ℝ := Sum.elim (fun _ ↦ c) v₂ (e.symm r)
    refine ⟨C, v, fun r ↦ ?_, fun r ↦ ?_, fun r₁ r₂ hne ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, ?_⟩
    · dsimp only [C]; rcases e.symm r with i | j <;> [exact hC₁m i; exact hC₂m j]
    · dsimp only [C]; rcases e.symm r with i | j
      · exact (hC₁sub i).trans (hFE₀.trans hE₀sub)
      · exact (hC₂sub j).trans sdiff_subset
    · have hne' : e.symm r₁ ≠ e.symm r₂ := fun h ↦ hne (e.symm.injective h)
      dsimp only [C, Function.onFun]
      rcases h₁ : e.symm r₁ with i₁ | j₁ <;> rcases h₂ : e.symm r₂ with i₂ | j₂
      · exact hC₁disj fun h ↦ hne' (by rw [h₁, h₂, h])
      · exact Set.disjoint_left.mpr fun _ ht1 ht2 ↦ (hC₂sub j₂ ht2).2 (hC₁sub i₁ ht1)
      · exact Set.disjoint_left.mpr fun _ ht1 ht2 ↦ (hC₂sub j₁ ht1).2 (hC₁sub i₂ ht2)
      · exact hC₂disj fun h ↦ hne' (by rw [h₁, h₂, h])
    · dsimp only [C]; rcases e.symm r with i | j <;> [exact hC₁eq i; exact hC₂eq j]
    · dsimp only [C, v]; rcases e.symm r with i | j
      · exact Or.inr ⟨(E₀, m, c), List.mem_cons_self, rfl, (hC₁sub i).trans hFE₀⟩
      · exact (hv₂ j).imp id fun ⟨p, hpL', hpv, hpsub⟩ ↦
          ⟨p, List.mem_cons_of_mem _ hpL', hpv, hpsub⟩
    · rw [← Equiv.sum_comp e v, Fintype.sum_sum_type]; simp [v, hv₂sum]

variable {α : IntervalEndpoint} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [BanachFunctionSpace α E] [IsSymmetricSpace α E]

private theorem norm_sum_avg_slice_le {ι : Type*} [Fintype ι]
    {A : ι → Set α.Elem} (hAm : ∀ j, MeasurableSet (A j)) (hAf : ∀ j, α.measure (A j) < ⊤)
    (hAdisj : Pairwise (Disjoint on A)) (k : ℕ)
    (C : ∀ _ : ι, Fin (k + 1) → Set α.Elem) (v : ι → Fin (k + 1) → ℝ) (x : E)
    (hCm : ∀ j r, MeasurableSet (C j r)) (hCsub : ∀ j r, C j r ⊆ A j)
    (hCdisj : ∀ j, Pairwise (Disjoint on C j))
    (hCeq : ∀ j r, α.measure (C j r) = α.measure (A j) / ((k : ℝ≥0∞) + 1))
    (hvdom : ∀ j r, ∀ t ∈ C j r, |v j r| ≤ |BanachFunctionSpace.toL0 x t|) :
    ‖∑ j : ι, (((k : ℝ) + 1)⁻¹ * ∑ r : Fin (k + 1), v j r) •
      indicatorElem α E (A j) (hAm j) (hAf j)‖ ≤ ‖x‖ := by
  classical
  let N : ℝ≥0∞ := (k : ℝ≥0∞) + 1
  have hN0 : N ≠ 0 := by simp [N]
  have hNtop : N ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩
  have hdisj_all : Pairwise (Disjoint on fun p : ι × Fin (k + 1) ↦ C p.1 p.2) := by
    rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ hne
    by_cases hj : j₁ = j₂
    · subst hj; exact hCdisj j₁ fun hr ↦ hne (Prod.ext rfl hr)
    · exact (hAdisj hj).mono (hCsub j₁ r₁) (hCsub j₂ r₂)
  let sm (m : Fin (k + 1)) (t : α.Elem) : ℝ :=
    ∑ j : ι, ∑ r : Fin (k + 1), (C j r).indicator (fun _ : α.Elem ↦ v j (r + m)) t
  have hsm_meas (m : Fin (k + 1)) : AEStronglyMeasurable (sm m) α.measure :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun r _ ↦
        aestronglyMeasurable_const.indicator (hCm j r)
  let smL0 (m : Fin (k + 1)) : α.Elem →ₘ[α.measure] ℝ := AEEqFun.mk (sm m) (hsm_meas m)
  have hsm_eval (m : Fin (k + 1)) {j₀ : ι} {r₀ : Fin (k + 1)} {t : α.Elem}
      (ht : t ∈ C j₀ r₀) : sm m t = v j₀ (r₀ + m) := by
    dsimp only [sm]; rw [Finset.sum_eq_single j₀, Finset.sum_eq_single r₀, Set.indicator_of_mem ht]
    · exact fun r _ hr ↦ Set.indicator_of_notMem
        (fun ht' ↦ Set.disjoint_left.mp (hCdisj j₀ hr.symm) ht ht') _
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · exact fun j _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ Set.indicator_of_notMem
        (fun ht' ↦ Set.disjoint_left.mp (hAdisj hj.symm) (hCsub j₀ r₀ ht) (hCsub j _ ht')) _
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hsm_out (m : Fin (k + 1)) {t : α.Elem} (ht : ∀ j r, t ∉ C j r) : sm m t = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r _ ↦ Set.indicator_of_notMem (ht j r) _
  have hdist_sm (m : Fin (k + 1)) {lam : ℝ} (hlam : 0 ≤ lam) :
      distFunc α (smL0 m) lam =
        ∑ j : ι, ∑ u : Fin (k + 1), if lam < |v j u| then α.measure (A j) / N else 0 := by
    rw [distFunc_mk]
    let S (p : ι × Fin (k + 1)) : Set α.Elem :=
      if lam < |v p.1 (p.2 + m)| then C p.1 p.2 else ∅
    have hset : {t : α.Elem | lam < |sm m t|} = ⋃ p : ι × Fin (k + 1), S p := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
      refine ⟨fun hlt ↦ ?_, fun ⟨⟨j, r⟩, htS⟩ ↦ ?_⟩
      · by_contra! hall
        rw [hsm_out m (fun j r htC ↦ by
          have h1 := hall (j, r); rw [hsm_eval m htC] at hlt; dsimp only [S] at h1
          exact (ite_eq_left_iff.mpr (fun hn ↦ (hn hlt).elim) ▸ h1) htC), abs_zero] at hlt
        linarith
      · split_ifs at htS with hv <;> [rwa [hsm_eval m htS]; exact htS.elim]
    have hSm (p : ι × Fin (k + 1)) : MeasurableSet (S p) := by
      dsimp only [S]; split_ifs <;> [exact hCm p.1 p.2; exact MeasurableSet.empty]
    have hSdisj : Pairwise (Disjoint on S) := fun p₁ p₂ hne ↦ by
      dsimp only [S, Function.onFun]; refine (hdisj_all hne).mono ?_ ?_ <;> (split_ifs <;> simp)
    rw [hset, measure_iUnion hSdisj hSm, tsum_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (∑ r : Fin (k + 1), α.measure (S (j, r))) =
        ∑ r : Fin (k + 1), if lam < |v j (r + m)| then α.measure (A j) / N else 0 from
      Finset.sum_congr rfl fun r _ ↦ by dsimp only [S]; split_ifs <;> simp [hCeq j r, N]]
    exact Equiv.sum_comp (Equiv.addRight m) fun u ↦ if lam < |v j u| then α.measure (A j) / N else 0
  obtain ⟨y₀, hy₀, hy₀_norm⟩ := BanachFunctionSpace.ideal (smL0 0) x (by
    filter_upwards [AEEqFun.coeFn_mk (sm 0) (hsm_meas 0)] with t ht; rw [ht]
    by_cases hex : ∃ j r, t ∈ C j r
    · obtain ⟨j, r, htC⟩ := hex; rw [hsm_eval 0 htC, add_zero]; exact hvdom j r t htC
    · push Not at hex; rw [hsm_out 0 hex, abs_zero]; exact abs_nonneg _)
  choose ym hym_L0 hym_norm using fun m ↦
    IsSymmetricSpace.mem_and_norm_eq_of_equimeasurable (smL0 m) y₀
      ((areEquimeasurable_iff_distFunc α _ _).mpr fun lam hlam ↦ by
        rw [hy₀, hdist_sm m hlam, hdist_sm 0 hlam])
  have hcover_ae (j : ι) : (⋃ r : Fin (k + 1), C j r : Set α.Elem) =ᵐ[α.measure] A j := by
    have hsub : (⋃ r : Fin (k + 1), C j r) ⊆ A j := iUnion_subset (hCsub j)
    have hmuU : α.measure (⋃ r : Fin (k + 1), C j r) = α.measure (A j) := by
      rw [measure_iUnion (hCdisj j) (hCm j), tsum_fintype]
      simp only [hCeq j, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [nsmul_eq_mul, show ((k + 1 : ℕ) : ℝ≥0∞) = N by simp [N], ENNReal.mul_div_cancel hN0 hNtop]
    exact ae_eq_of_subset_sdiff_null hsub <| by
      rw [measure_sdiff hsub (MeasurableSet.iUnion (hCm j)).nullMeasurableSet (hmuU ▸ (hAf j).ne),
        hmuU, tsub_self]
  have havg_eq : (((k : ℝ) + 1)⁻¹ • ∑ m : Fin (k + 1), ym m) =
      ∑ j : ι, (((k : ℝ) + 1)⁻¹ * ∑ u : Fin (k + 1), v j u) •
        indicatorElem α E (A j) (hAm j) (hAf j) := by
    apply BanachFunctionSpace.toL0_injective (α := α)
    rw [map_smul, map_sum, map_sum]; apply AEEqFun.ext
    have hym_mk (m : Fin (k + 1)) :
        ⇑(BanachFunctionSpace.toL0 (α := α) (ym m)) =ᵐ[α.measure] sm m :=
      hym_L0 m ▸ AEEqFun.coeFn_mk (sm m) (hsm_meas m)
    have h1 : ⇑(((k : ℝ) + 1)⁻¹ • ∑ m : Fin (k + 1), BanachFunctionSpace.toL0 (α := α) (ym m))
        =ᵐ[α.measure] fun t ↦ ((k : ℝ) + 1)⁻¹ * ∑ m : Fin (k + 1), sm m t := by
      filter_upwards [AEEqFun.coeFn_smul (((k : ℝ) + 1)⁻¹ : ℝ)
          (∑ m : Fin (k + 1), BanachFunctionSpace.toL0 (α := α) (ym m)),
        coeFn_sum α Finset.univ (fun m ↦ BanachFunctionSpace.toL0 (α := α) (ym m)),
        ae_all_iff.mpr hym_mk] with t hsm hsum hmk
      rw [hsm, Pi.smul_apply, smul_eq_mul, hsum]
      exact congrArg (((k : ℝ) + 1)⁻¹ * ·) (Finset.sum_congr rfl fun m _ ↦ hmk m)
    let c (j : ι) : ℝ := ((k : ℝ) + 1)⁻¹ * ∑ u : Fin (k + 1), v j u
    have hterm_ae (j : ι) : ⇑(BanachFunctionSpace.toL0 (α := α)
        (c j • indicatorElem α E (A j) (hAm j) (hAf j))) =ᵐ[α.measure]
        fun t ↦ c j * (A j).indicator (fun _ ↦ (1 : ℝ)) t := by
      rw [map_smul, toL0_indicatorElem]
      filter_upwards [AEEqFun.coeFn_smul (c j) (AEEqFun.mk ((A j).indicator fun _ ↦ (1 : ℝ)) _),
        AEEqFun.coeFn_mk ((A j).indicator fun _ ↦ (1 : ℝ)) _] with t hsm hmk
      rw [hsm, Pi.smul_apply, smul_eq_mul, hmk]
    have h2 : ⇑(∑ j : ι, BanachFunctionSpace.toL0 (α := α)
        (c j • indicatorElem α E (A j) (hAm j) (hAf j))) =ᵐ[α.measure]
        fun t ↦ ∑ j : ι, c j * (A j).indicator (fun _ ↦ (1 : ℝ)) t := by
      filter_upwards [coeFn_sum α Finset.univ (fun j ↦ BanachFunctionSpace.toL0 (α := α)
          (c j • indicatorElem α E (A j) (hAm j) (hAf j))),
        ae_all_iff.mpr hterm_ae] with t hsum hterm
      exact hsum.trans (Finset.sum_congr rfl fun j _ ↦ hterm j)
    filter_upwards [h1, h2, ae_all_iff.mpr fun j ↦ (hcover_ae j).mem_iff] with t ht1 ht2 hcov
    rw [ht1, ht2]
    by_cases hex : ∃ j, t ∈ A j
    · obtain ⟨j₀, htj₀⟩ := hex; obtain ⟨r₀, htr₀⟩ := mem_iUnion.mp ((hcov j₀).mpr htj₀)
      rw [(Finset.sum_congr rfl fun m _ ↦ hsm_eval m htr₀).trans
          (Equiv.sum_comp (Equiv.addLeft r₀) (v j₀)),
        Finset.sum_eq_single j₀, Set.indicator_of_mem htj₀, mul_one]
      · exact fun j _ hj ↦ by rw [Set.indicator_of_notMem
          (fun htj ↦ Set.disjoint_left.mp (hAdisj hj.symm) htj₀ htj), mul_zero]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · push Not at hex; simp [hsm_out _ (fun j r htC ↦ hex j (hCsub j r htC)), hex]
  rw [← havg_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc ((k : ℝ) + 1)⁻¹ * ‖∑ m : Fin (k + 1), ym m‖
      ≤ ((k : ℝ) + 1)⁻¹ * ∑ m : Fin (k + 1), ‖ym m‖ := by gcongr; exact norm_sum_le _ _
    _ ≤ ((k : ℝ) + 1)⁻¹ * ∑ _ : Fin (k + 1), ‖x‖ := by
        gcongr with m _; exact (hym_norm m).trans_le hy₀_norm
    _ = ‖x‖ := by simp [Nat.cast_add]; field_simp

private theorem tendsto_natFloor_div (p : ℝ) (hp : 0 ≤ p) :
    Tendsto (fun k : ℕ ↦ (⌊p * ((k : ℝ) + 1)⌋₊ : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 p) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun k : ℕ ↦ p - 1 / ((k : ℝ) + 1)) (h := fun _ ↦ p)
    (by simpa using (tendsto_const_nhds (x := p)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
    tendsto_const_nhds (fun k ↦ ?_) fun k ↦ ?_
  · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    change p - 1 / ((k : ℝ) + 1) ≤ _; rw [sub_div' hk.ne', le_div_iff₀ hk]
    linarith [Nat.lt_floor_add_one (p * ((k : ℝ) + 1)),
      div_mul_cancel₀ (p * ((k : ℝ) + 1) - 1) hk.ne']
  · rw [div_le_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)

private theorem norm_sum_simpleFunc_avg_le {ι : Type*} [Fintype ι]
    {A : ι → Set α.Elem} (hAm : ∀ j, MeasurableSet (A j))
    (hApos : ∀ j, 0 < α.measure (A j)) (hAf : ∀ j, α.measure (A j) < ⊤)
    (hAdisj : Pairwise (Disjoint on A)) (x : E) (g : SimpleFunc α.Elem ℝ)
    (hgdom : ∀ t, |g t| ≤ |BanachFunctionSpace.toL0 x t|) :
    ‖∑ j : ι, ((α.measure.real (A j))⁻¹ * ∫ t in A j, g t ∂α.measure) •
      indicatorElem α E (A j) (hAm j) (hAf j)‖ ≤ ‖x‖ := by
  let coeff (k : ℕ) (j : ι) : ℝ := ((k : ℝ) + 1)⁻¹ * ∑ c ∈ g.range,
    (⌊(α.measure.real (A j ∩ g ⁻¹' {c}) / α.measure.real (A j)) * ((k : ℝ) + 1)⌋₊ : ℝ) * c
  have hbound_k (k : ℕ) :
      ‖∑ j : ι, coeff k j • indicatorElem α E (A j) (hAm j) (hAf j)‖ ≤ ‖x‖ := by
    let N : ℝ≥0∞ := (k : ℝ≥0∞) + 1
    have hN0 : N ≠ 0 := by simp [N]
    have hNtop : N ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩
    have hex_j (j : ι) :
        ∃ (Cj : Fin (k + 1) → Set α.Elem) (vj : Fin (k + 1) → ℝ),
          (∀ r, MeasurableSet (Cj r)) ∧ (∀ r, Cj r ⊆ A j) ∧ Pairwise (Disjoint on Cj) ∧
          (∀ r, α.measure (Cj r) = α.measure (A j) / N) ∧
          (∀ r, ∀ t ∈ Cj r, |vj r| ≤ |BanachFunctionSpace.toL0 x t|) ∧
          (∑ r : Fin (k + 1), vj r) = ∑ c ∈ g.range,
            (⌊(α.measure.real (A j ∩ g ⁻¹' {c}) / α.measure.real (A j)) *
              ((k : ℝ) + 1)⌋₊ : ℝ) * c := by
      let δ : ℝ≥0∞ := α.measure (A j) / N
      have hAj_pos : 0 < α.measure.real (A j) := ENNReal.toReal_pos (hApos j).ne' (hAf j).ne
      let mc (c : ℝ) : ℕ :=
        ⌊(α.measure.real (A j ∩ g ⁻¹' {c}) / α.measure.real (A j)) * ((k : ℝ) + 1)⌋₊
      let L : List (Set α.Elem × ℕ × ℝ) := g.range.toList.map fun c ↦ (A j ∩ g ⁻¹' {c}, mc c, c)
      have hpart_sum :
          (∑ c ∈ g.range, α.measure.real (A j ∩ g ⁻¹' {c})) = α.measure.real (A j) := by
        have hmu : α.measure (A j) = ∑ c ∈ g.range, α.measure (A j ∩ g ⁻¹' {c}) := by
          conv_lhs => rw [show A j = ⋃ c ∈ g.range, A j ∩ g ⁻¹' {c} by
            ext t; simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
            exact ⟨fun htA ↦ ⟨g t, g.mem_range_self t, htA, rfl⟩, fun ⟨_, _, htA, _⟩ ↦ htA⟩]
          exact measure_biUnion_finset
            (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2))
            fun c _ ↦ (hAm j).inter (g.measurableSet_fiber c)
        simp only [Measure.real, hmu]
        exact (ENNReal.toReal_sum fun _ _ ↦
          ((measure_mono inter_subset_left).trans_lt (hAf j)).ne).symm
      have hsum_le : (L.map (fun p ↦ p.2.1)).sum ≤ k + 1 := by
        rw [show L.map (fun p ↦ p.2.1) = g.range.toList.map mc by
            simp [L, List.map_map, Function.comp_def], g.range.sum_map_toList]
        refine Nat.cast_le (α := ℝ).mp ?_; push_cast
        calc (∑ c ∈ g.range, (mc c : ℝ))
            ≤ ∑ c ∈ g.range, (α.measure.real (A j ∩ g ⁻¹' {c}) / α.measure.real (A j)) *
                ((k : ℝ) + 1) := Finset.sum_le_sum fun _ _ ↦ Nat.floor_le (by positivity)
          _ = (k : ℝ) + 1 := by
              rw [← Finset.sum_mul, ← Finset.sum_div, hpart_sum, div_self hAj_pos.ne', one_mul]
      have hnδ : (k + 1) • δ ≤ α.measure (A j) := by
        rw [nsmul_eq_mul, show ((k + 1 : ℕ) : ℝ≥0∞) = N by simp [N],
          ENNReal.mul_div_cancel hN0 hNtop]
      have hmemL : ∀ p ∈ L, MeasurableSet p.1 ∧ p.1 ⊆ A j ∧ p.2.1 • δ ≤ α.measure p.1 := by
        intro p hp; simp only [L, List.mem_map] at hp; obtain ⟨c, _, rfl⟩ := hp
        refine ⟨(hAm j).inter (g.measurableSet_fiber c), inter_subset_left, ?_⟩
        have hfin_c : α.measure (A j ∩ g ⁻¹' {c}) ≠ ⊤ :=
          ((measure_mono inter_subset_left).trans_lt (hAf j)).ne
        have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [nsmul_eq_mul, show δ = ENNReal.ofReal (α.measure.real (A j) / ((k : ℝ) + 1)) by
            rw [ENNReal.ofReal_div_of_pos hkpos, Measure.real, ENNReal.ofReal_toReal (hAf j).ne,
              ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast,
              ENNReal.ofReal_one],
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_toReal hfin_c, ← Measure.real_def]
        exact ENNReal.ofReal_le_ofReal <|
          (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans_eq
            (by field_simp [hAj_pos.ne', hkpos.ne'])
      have hpwL : L.Pairwise (fun p q ↦ Disjoint p.1 q.1) :=
        List.pairwise_map.mpr <| g.range.nodup_toList.pairwise_of_forall_ne fun _ _ _ _ hne ↦
          Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2)
      obtain ⟨Cj, vj, hCm, hCsub, hCdisj, hCeq, hv, hvsum⟩ :=
        exists_slices_for_list α (ENNReal.div_ne_top (hAf j).ne hN0) L (hAm j) (hAf j).ne
          (k + 1) hsum_le hnδ hmemL hpwL
      refine ⟨Cj, vj, hCm, hCsub, hCdisj, hCeq, fun r t ht ↦ ?_, ?_⟩
      · rcases hv r with h0 | ⟨p, hpL, hvr, hsubp⟩
        · rw [h0, abs_zero]; exact abs_nonneg _
        · simp only [L, List.mem_map] at hpL; obtain ⟨c, _, rfl⟩ := hpL
          rw [hvr]; exact (hsubp ht).2 ▸ hgdom t
      · rw [hvsum, show L.map (fun p ↦ (p.2.1 : ℝ) * p.2.2) =
            g.range.toList.map (fun c ↦ (mc c : ℝ) * c) by
            simp [L, List.map_map, Function.comp_def], g.range.sum_map_toList]
    choose C v hCm hCsub hCdisj hCeq hvdom hvsum using hex_j
    simpa only [coeff, hvsum] using
      norm_sum_avg_slice_le hAm hAf hAdisj k C v x hCm hCsub hCdisj hCeq hvdom
  have hlim_coeff (j : ι) : Tendsto (fun k ↦ coeff k j) atTop
      (𝓝 ((α.measure.real (A j))⁻¹ * ∫ t in A j, g t ∂α.measure)) := by
    have : IsFiniteMeasure (α.measure.restrict (A j)) := isFiniteMeasure_restrict.mpr (hAf j).ne
    rw [show (fun k : ℕ ↦ coeff k j) = fun k : ℕ ↦ ∑ c ∈ g.range,
        ((⌊(α.measure.real (A j ∩ g ⁻¹' {c}) / α.measure.real (A j)) * ((k : ℝ) + 1)⌋₊ : ℝ) /
          ((k : ℝ) + 1)) * c from
      funext fun _ ↦ by simp only [coeff, Finset.mul_sum, div_eq_inv_mul, mul_assoc]]
    rw [show ((α.measure.real (A j))⁻¹ * ∫ t in A j, g t ∂α.measure) =
        ∑ c ∈ g.range, (α.measure.real (A j ∩ g ⁻¹' {c}) / α.measure.real (A j)) * c by
      rw [g.integral_eq_sum g.integrable_of_isFiniteMeasure, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [smul_eq_mul, measureReal_restrict_apply (g.measurableSet_fiber c), Set.inter_comm]; ring]
    exact tendsto_finsetSum g.range fun c _ ↦ (tendsto_natFloor_div _ (by positivity)).mul_const c
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp
    (tendsto_finsetSum Finset.univ fun j _ ↦ (hlim_coeff j).smul_const _))
    (Eventually.of_forall hbound_k)

/-- Every function in a symmetric Banach function space on $I$ is integrable over any measurable
subset of finite Lebesgue measure. -/
theorem integrableOn_toL0 (x : E) {A : Set α.Elem} (hAm : MeasurableSet A)
    (hAf : α.measure A < ⊤) : IntegrableOn (BanachFunctionSpace.toL0 x) A α.measure := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ α.measure A) with h0 | hpos
  · rw [IntegrableOn, Measure.restrict_eq_zero.mpr h0.symm]; exact integrable_zero_measure
  · refine ⟨(BanachFunctionSpace.toL0 x).aestronglyMeasurable.restrict, ?_⟩
    change ∫⁻ t in A, ‖BanachFunctionSpace.toL0 x t‖ₑ ∂α.measure < ⊤
    let f (t : α.Elem) : ℝ≥0∞ := ENNReal.ofReal |BanachFunctionSpace.toL0 x t|
    rw [show (∫⁻ t in A, ‖BanachFunctionSpace.toL0 x t‖ₑ ∂α.measure) = ∫⁻ t in A, f t ∂α.measure
      from lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal_abs _]
    have hf_meas : Measurable f := ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (BanachFunctionSpace.toL0 x).measurable)
    let sn (n : ℕ) : SimpleFunc α.Elem ℝ≥0∞ := SimpleFunc.eapprox f n
    let gn (n : ℕ) : SimpleFunc α.Elem ℝ := (sn n).map ENNReal.toReal
    have hsn_lt (n : ℕ) (t : α.Elem) : sn n t < ⊤ :=
      (eapprox_le hf_meas n t).trans_lt ENNReal.ofReal_lt_top
    have hgn_nonneg (n : ℕ) (t : α.Elem) : 0 ≤ gn n t := ENNReal.toReal_nonneg
    have hgn_le (n : ℕ) (t : α.Elem) : gn n t ≤ |BanachFunctionSpace.toL0 x t| :=
      ENNReal.toReal_ofReal (abs_nonneg _) ▸
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (eapprox_le hf_meas n t)
    have hnorm_pos : 0 < ‖indicatorElem α E A hAm hAf‖ := norm_indicatorElem_pos hAm hpos hAf
    have hAj_pos : 0 < α.measure.real A := ENNReal.toReal_pos hpos.ne' hAf.ne
    let bound : ℝ≥0∞ := ENNReal.ofReal (α.measure.real A * ‖x‖ / ‖indicatorElem α E A hAm hAf‖)
    have hlint_le (n : ℕ) : ∫⁻ t in A, sn n t ∂α.measure ≤ bound := by
      have hstep := norm_sum_simpleFunc_avg_le (ι := Unit) (A := fun _ ↦ A)
        (fun _ ↦ hAm) (fun _ ↦ hpos) (fun _ ↦ hAf) (fun _ _ hne ↦ (hne rfl).elim) x (gn n)
        fun t ↦ (abs_of_nonneg (hgn_nonneg n t)).trans_le (hgn_le n t)
      simp only [Fintype.univ_punit, Finset.sum_singleton, norm_smul, Real.norm_eq_abs] at hstep
      have hint_nonneg : 0 ≤ ∫ t in A, gn n t ∂α.measure := integral_nonneg (hgn_nonneg n)
      rw [abs_of_nonneg (by positivity)] at hstep
      have hint_bound : ∫ t in A, gn n t ∂α.measure ≤
          α.measure.real A * ‖x‖ / ‖indicatorElem α E A hAm hAf‖ := by
        rw [le_div_iff₀ hnorm_pos]
        exact (by field_simp [hAj_pos.ne'] : (∫ t in A, gn n t ∂α.measure) *
            ‖indicatorElem α E A hAm hAf‖ = α.measure.real A *
            ((α.measure.real A)⁻¹ * (∫ t in A, gn n t ∂α.measure) *
              ‖indicatorElem α E A hAm hAf‖)).trans_le (by gcongr)
      have : IsFiniteMeasure (α.measure.restrict A) := isFiniteMeasure_restrict.mpr hAf.ne
      rw [show ∫⁻ t in A, sn n t ∂α.measure = ENNReal.ofReal (∫ t in A, gn n t ∂α.measure) by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hgn_nonneg n))
          (gn n).aestronglyMeasurable, ENNReal.ofReal_toReal]
        · exact lintegral_congr fun t ↦ (ENNReal.ofReal_toReal (hsn_lt n t).ne).symm
        · refine ne_of_lt (lt_of_eq_of_lt (lintegral_congr fun t ↦
            (Real.eNorm_of_nonneg (hgn_nonneg n t)).symm)
            ((gn n).integrable_of_isFiniteMeasure (μ := α.measure.restrict A)).hasFiniteIntegral)]
      exact ENNReal.ofReal_le_ofReal hint_bound
    rw [show ∫⁻ t in A, f t ∂α.measure = ⨆ n, ∫⁻ t in A, sn n t ∂α.measure by
      rw [← lintegral_iSup (fun n ↦ (sn n).measurable) (SimpleFunc.monotone_eapprox f)]
      exact lintegral_congr fun t ↦ (SimpleFunc.iSup_eapprox_apply hf_meas t).symm]
    exact (iSup_le hlint_le).trans_lt ENNReal.ofReal_lt_top

/-- Finite-cell conditional averaging contraction bound in a symmetric Banach function space. -/
theorem norm_sum_cell_avg_le {ι : Type*} [Fintype ι]
    {A : ι → Set α.Elem} (hAm : ∀ j, MeasurableSet (A j))
    (hApos : ∀ j, 0 < α.measure (A j)) (hAf : ∀ j, α.measure (A j) < ⊤)
    (hAdisj : Pairwise (Disjoint on A)) (x : E) :
    ‖∑ j : ι, ((α.measure.real (A j))⁻¹ *
        ∫ t in A j, BanachFunctionSpace.toL0 x t ∂α.measure) •
      indicatorElem α E (A j) (hAm j) (hAf j)‖ ≤ ‖x‖ := by
  let fx : α.Elem → ℝ := BanachFunctionSpace.toL0 x
  have hfx : Measurable fx := (BanachFunctionSpace.toL0 x).measurable
  let gn (n : ℕ) : SimpleFunc α.Elem ℝ := approxSimpleFunc fx n
  have hint_j (j : ι) : Tendsto (fun n ↦ ∫ t in A j, gn n t ∂α.measure) atTop
      (𝓝 (∫ t in A j, fx t ∂α.measure)) :=
    tendsto_integral_of_dominated_convergence (fun t ↦ |fx t|)
      (fun n ↦ (gn n).aestronglyMeasurable) (integrableOn_toL0 x (hAm j) (hAf j)).norm
      (fun n ↦ Eventually.of_forall fun t ↦ Real.norm_eq_abs _ ▸ abs_approxSimpleFunc_le hfx n t)
      (Eventually.of_forall (tendsto_approxSimpleFunc hfx))
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp
    (tendsto_finsetSum Finset.univ fun j _ ↦ ((hint_j j).const_mul _).smul_const _))
    (Eventually.of_forall fun n ↦
      norm_sum_simpleFunc_avg_le hAm hApos hAf hAdisj x (gn n) (abs_approxSimpleFunc_le hfx n))

private structure FiniteCellCollection (α : IntervalEndpoint) where
  cells : Finset (Set α.Elem)
  measurable : ∀ A ∈ cells, MeasurableSet A
  pos_measure : ∀ A ∈ cells, 0 < α.measure A
  lt_top_measure : ∀ A ∈ cells, α.measure A < ⊤
  pairwiseDisjoint : (cells : Set (Set α.Elem)).PairwiseDisjoint id

private instance (α : IntervalEndpoint) : Preorder (FiniteCellCollection α) where
  le 𝒜 𝒜' := ∀ A ∈ 𝒜.cells, ∃ S ⊆ 𝒜'.cells, (A : Set α.Elem) =ᵐ[α.measure] ⋃ B ∈ S, B
  le_refl 𝒜 A hA := by classical exact ⟨{A}, Finset.singleton_subset_iff.mpr hA, by simp⟩
  le_trans 𝒜₁ 𝒜₂ 𝒜₃ h12 h23 A hA := by
    classical
    obtain ⟨S, hS, hAS⟩ := h12 A hA
    choose T hT hBT using fun B (hB : B ∈ S) ↦ h23 B (hS hB)
    refine ⟨S.attach.biUnion (fun b ↦ T b.1 b.2), fun C hC ↦ ?_, hAS.trans ?_⟩
    · obtain ⟨b, -, hCT⟩ := Finset.mem_biUnion.mp hC; exact hT b.1 b.2 hCT
    · filter_upwards [ae_all_iff.mpr fun b : ↥S ↦ (hBT b.1 b.2).mem_iff] with t ht
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · obtain ⟨B, hBS, htB⟩ := mem_iUnion₂.mp h1
        obtain ⟨C, hCT, htC⟩ := mem_iUnion₂.mp ((ht ⟨B, hBS⟩).mp htB)
        exact mem_iUnion₂.mpr ⟨C, Finset.mem_biUnion.mpr ⟨⟨B, hBS⟩, Finset.mem_attach _ _, hCT⟩,
          htC⟩
      · obtain ⟨C, hCU, htC⟩ := mem_iUnion₂.mp h2; obtain ⟨b, -, hCT⟩ := Finset.mem_biUnion.mp hCU
        exact mem_iUnion₂.mpr ⟨b.1, b.2, (ht b).mpr (mem_iUnion₂.mpr ⟨C, hCT, htC⟩)⟩

private instance (α : IntervalEndpoint) : Nonempty (FiniteCellCollection α) := by
  let A₀ : Set α.Elem := Subtype.val ⁻¹' Set.Ico (0 : ℝ) (1 / 2)
  exact ⟨{ cells := {A₀}
           measurable := fun A hA ↦
             Finset.mem_singleton.mp hA ▸ measurable_subtype_coe measurableSet_Ico
           pos_measure := fun A hA ↦ by
             rw [Finset.mem_singleton.mp hA, α.measure_preimage_Ico_half]; norm_num
           lt_top_measure := fun A hA ↦ by
             rw [Finset.mem_singleton.mp hA, α.measure_preimage_Ico_half]
             exact ENNReal.ofReal_lt_top
           pairwiseDisjoint := Finset.coe_singleton A₀ ▸ Set.pairwiseDisjoint_singleton A₀ id }⟩

private noncomputable def commonCells {α : IntervalEndpoint}
    (𝒜₁ 𝒜₂ : FiniteCellCollection α) : Finset (Set α.Elem) :=
  let _ := Classical.decEq (Set α.Elem)
  (((𝒜₁.cells ×ˢ 𝒜₂.cells).image fun p ↦ p.1 ∩ p.2) ∪
    𝒜₁.cells.image (fun A ↦ A \ ⋃ B ∈ 𝒜₂.cells, B) ∪
      𝒜₂.cells.image (fun B ↦ B \ ⋃ A ∈ 𝒜₁.cells, A)).filter fun C ↦ 0 < α.measure C

private theorem mem_commonCells_iff {α : IntervalEndpoint} {𝒜₁ 𝒜₂ : FiniteCellCollection α}
    {C : Set α.Elem} : C ∈ commonCells 𝒜₁ 𝒜₂ ↔
      ((∃ A ∈ 𝒜₁.cells, ∃ B ∈ 𝒜₂.cells, C = A ∩ B) ∨
        (∃ A ∈ 𝒜₁.cells, C = A \ ⋃ B ∈ 𝒜₂.cells, B) ∨
        (∃ B ∈ 𝒜₂.cells, C = B \ ⋃ A ∈ 𝒜₁.cells, A)) ∧ 0 < α.measure C := by
  classical
  simp only [commonCells, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Prod.exists]
  refine and_congr_left' ⟨?_, ?_⟩
  · rintro ((⟨A, B, ⟨hA, hB⟩, rfl⟩ | ⟨A, hA, rfl⟩) | ⟨B, hB, rfl⟩) <;>
      [exact Or.inl ⟨A, hA, B, hB, rfl⟩; exact Or.inr (Or.inl ⟨A, hA, rfl⟩);
       exact Or.inr (Or.inr ⟨B, hB, rfl⟩)]
  · rintro (⟨A, hA, B, hB, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩) <;>
      [exact Or.inl (Or.inl ⟨A, B, ⟨hA, hB⟩, rfl⟩); exact Or.inl (Or.inr ⟨A, hA, rfl⟩);
       exact Or.inr ⟨B, hB, rfl⟩]

private theorem commonCells_symm {α : IntervalEndpoint} (𝒜₁ 𝒜₂ : FiniteCellCollection α) :
    commonCells 𝒜₁ 𝒜₂ = commonCells 𝒜₂ 𝒜₁ := by
  ext C; simp only [mem_commonCells_iff]
  have hswap {P Q : FiniteCellCollection α} :
      ((∃ A ∈ P.cells, ∃ B ∈ Q.cells, C = A ∩ B) ∨
        (∃ A ∈ P.cells, C = A \ ⋃ B ∈ Q.cells, B) ∨
        (∃ B ∈ Q.cells, C = B \ ⋃ A ∈ P.cells, A)) →
      ((∃ A ∈ Q.cells, ∃ B ∈ P.cells, C = A ∩ B) ∨
        (∃ A ∈ Q.cells, C = A \ ⋃ B ∈ P.cells, B) ∨
        (∃ B ∈ P.cells, C = B \ ⋃ A ∈ Q.cells, A)) := by
    rintro (⟨A, hA, B, hB, rfl⟩ | h1 | h2)
    · exact Or.inl ⟨B, hB, A, hA, Set.inter_comm A B⟩
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)
  exact and_congr_left' ⟨hswap, hswap⟩

private noncomputable def commonRefinement {α : IntervalEndpoint}
    (𝒜₁ 𝒜₂ : FiniteCellCollection α) : FiniteCellCollection α where
  cells := commonCells 𝒜₁ 𝒜₂
  measurable C hC := by
    rcases (mem_commonCells_iff.mp hC).1 with ⟨A, hA, B, hB, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩
    · exact (𝒜₁.measurable A hA).inter (𝒜₂.measurable B hB)
    · exact (𝒜₁.measurable A hA).diff (𝒜₂.cells.measurableSet_biUnion 𝒜₂.measurable)
    · exact (𝒜₂.measurable B hB).diff (𝒜₁.cells.measurableSet_biUnion 𝒜₁.measurable)
  pos_measure _ hC := (mem_commonCells_iff.mp hC).2
  lt_top_measure C hC := by
    rcases (mem_commonCells_iff.mp hC).1 with ⟨A, hA, _, _, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩
    · exact (measure_mono inter_subset_left).trans_lt (𝒜₁.lt_top_measure A hA)
    · exact (measure_mono sdiff_subset).trans_lt (𝒜₁.lt_top_measure A hA)
    · exact (measure_mono sdiff_subset).trans_lt (𝒜₂.lt_top_measure B hB)
  pairwiseDisjoint C₁ hC₁ C₂ hC₂ hne := by
    rw [Function.onFun, id_eq, id_eq, Set.disjoint_iff_inter_eq_empty]; by_contra hne_emp
    obtain ⟨t, ht₁, ht₂⟩ := Set.nonempty_iff_ne_empty.mpr hne_emp
    have hu₁ {A A'} (hA : A ∈ 𝒜₁.cells) (hA' : A' ∈ 𝒜₁.cells) (htA : t ∈ A) (htA' : t ∈ A') :
        A = A' := by_contra fun h ↦ Set.disjoint_left.mp (𝒜₁.pairwiseDisjoint hA hA' h) htA htA'
    have hu₂ {B B'} (hB : B ∈ 𝒜₂.cells) (hB' : B' ∈ 𝒜₂.cells) (htB : t ∈ B) (htB' : t ∈ B') :
        B = B' := by_contra fun h ↦ Set.disjoint_left.mp (𝒜₂.pairwiseDisjoint hB hB' h) htB htB'
    rcases (mem_commonCells_iff.mp hC₁).1 with
        ⟨A₁, hA₁, B₁, hB₁, rfl⟩ | ⟨A₁, hA₁, rfl⟩ | ⟨B₁, hB₁, rfl⟩ <;>
      rcases (mem_commonCells_iff.mp hC₂).1 with
        ⟨A₂, hA₂, B₂, hB₂, rfl⟩ | ⟨A₂, hA₂, rfl⟩ | ⟨B₂, hB₂, rfl⟩
    · exact hne (by rw [hu₁ hA₁ hA₂ ht₁.1 ht₂.1, hu₂ hB₁ hB₂ ht₁.2 ht₂.2])
    · exact ht₂.2 (mem_iUnion₂.mpr ⟨B₁, hB₁, ht₁.2⟩)
    · exact ht₂.2 (mem_iUnion₂.mpr ⟨A₁, hA₁, ht₁.1⟩)
    · exact ht₁.2 (mem_iUnion₂.mpr ⟨B₂, hB₂, ht₂.2⟩)
    · exact hne (by rw [hu₁ hA₁ hA₂ ht₁.1 ht₂.1])
    · exact ht₁.2 (mem_iUnion₂.mpr ⟨B₂, hB₂, ht₂.1⟩)
    · exact ht₁.2 (mem_iUnion₂.mpr ⟨A₂, hA₂, ht₂.1⟩)
    · exact ht₁.2 (mem_iUnion₂.mpr ⟨A₂, hA₂, ht₂.1⟩)
    · exact hne (by rw [hu₂ hB₁ hB₂ ht₁.1 ht₂.1])

private theorem le_commonRefinement_left {α : IntervalEndpoint}
    (𝒜₁ 𝒜₂ : FiniteCellCollection α) : 𝒜₁ ≤ commonRefinement 𝒜₁ 𝒜₂ := by
  classical
  intro A hA
  let U₂ : Set α.Elem := ⋃ B ∈ 𝒜₂.cells, B
  let S₀ : Finset (Set α.Elem) := insert (A \ U₂) (𝒜₂.cells.image fun B ↦ A ∩ B)
  let S : Finset (Set α.Elem) := S₀.filter fun C ↦ 0 < α.measure C
  have hS_sub : S ⊆ (commonRefinement 𝒜₁ 𝒜₂).cells := fun C hC ↦ by
    obtain ⟨hCS₀, hCpos⟩ := Finset.mem_filter.mp hC
    refine mem_commonCells_iff.mpr ⟨?_, hCpos⟩
    rcases Finset.mem_insert.mp hCS₀ with rfl | himg
    · exact Or.inr (Or.inl ⟨A, hA, rfl⟩)
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp himg; exact Or.inl ⟨A, hA, B, hB, rfl⟩
  have hA_eq : A = ⋃ C ∈ S₀, C := by
    ext t; simp only [S₀, Finset.mem_insert, Finset.mem_image, mem_iUnion]
    refine ⟨fun htA ↦ ?_, fun ⟨C, hC, htC⟩ ↦ by rcases hC with rfl | ⟨_, _, rfl⟩ <;> exact htC.1⟩
    by_cases htU₂ : t ∈ U₂
    · obtain ⟨B, hB, htB⟩ := mem_iUnion₂.mp htU₂; exact ⟨A ∩ B, Or.inr ⟨B, hB, rfl⟩, htA, htB⟩
    · exact ⟨A \ U₂, Or.inl rfl, htA, htU₂⟩
  refine ⟨S, hS_sub, hA_eq ▸ (ae_eq_of_subset_sdiff_null
    (biUnion_subset_biUnion_left (Finset.filter_subset _ _)) ?_).symm⟩
  refine measure_mono_null (t := ⋃ C ∈ S₀.filter (fun C ↦ ¬ 0 < α.measure C), C)
    (fun t ⟨ht0, htn⟩ ↦ ?_) ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun C hC ↦
      le_antisymm (not_lt.mp (Finset.mem_filter.mp hC).2) zero_le)
  obtain ⟨C, hCS₀, htC⟩ := mem_iUnion₂.mp ht0
  exact mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hCS₀, fun hp ↦
    htn (mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hCS₀, hp⟩, htC⟩)⟩, htC⟩

private instance (α : IntervalEndpoint) : IsDirected (FiniteCellCollection α) (· ≤ ·) where
  directed 𝒜₁ 𝒜₂ := ⟨commonRefinement 𝒜₁ 𝒜₂, le_commonRefinement_left 𝒜₁ 𝒜₂, fun B hB ↦ by
    obtain ⟨S, hS, hBS⟩ := le_commonRefinement_left 𝒜₂ 𝒜₁ B hB
    exact ⟨S, fun C hC ↦ by simpa [commonRefinement, commonCells_symm] using hS hC, hBS⟩⟩

private noncomputable def cellAvgLinear (𝒜 : FiniteCellCollection α) : E →ₗ[ℝ] E where
  toFun x := ∑ A ∈ 𝒜.cells.attach,
    ((α.measure.real A.1)⁻¹ * ∫ t in A.1, BanachFunctionSpace.toL0 x t ∂α.measure) •
      indicatorElem α E A.1 (𝒜.measurable A.1 A.2) (𝒜.lt_top_measure A.1 A.2)
  map_add' x y := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hadd : (fun t ↦ BanachFunctionSpace.toL0 (α := α) (x + y) t) =ᵐ[α.measure.restrict A.1]
        fun t ↦ BanachFunctionSpace.toL0 x t + BanachFunctionSpace.toL0 y t := by
      rw [LinearMap.map_add]; exact ae_restrict_of_ae (AEEqFun.coeFn_add _ _)
    rw [integral_congr_ae hadd,
      integral_add (integrableOn_toL0 x (𝒜.measurable A.1 A.2) (𝒜.lt_top_measure A.1 A.2))
        (integrableOn_toL0 y (𝒜.measurable A.1 A.2) (𝒜.lt_top_measure A.1 A.2)),
      mul_add, add_smul]
  map_smul' c x := by
    rw [RingHom.id_apply, Finset.smul_sum]; refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hsm : (fun t ↦ BanachFunctionSpace.toL0 (α := α) (c • x) t) =ᵐ[α.measure.restrict A.1]
        fun t ↦ c * BanachFunctionSpace.toL0 x t := by
      rw [LinearMap.map_smul]; exact ae_restrict_of_ae (AEEqFun.coeFn_smul _ _)
    rw [integral_congr_ae hsm, integral_const_mul, ← smul_assoc, smul_eq_mul]; ring_nf

private noncomputable def cellAvgCLM (𝒜 : FiniteCellCollection α) : E →L[ℝ] E :=
  (cellAvgLinear (E := E) 𝒜).mkContinuous 1 fun x ↦ by
    rw [one_mul]; change ‖∑ A : ↥𝒜.cells, _‖ ≤ ‖x‖
    exact norm_sum_cell_avg_le
      (fun A : ↥𝒜.cells ↦ 𝒜.measurable A.1 A.2) (fun A : ↥𝒜.cells ↦ 𝒜.pos_measure A.1 A.2)
      (fun A : ↥𝒜.cells ↦ 𝒜.lt_top_measure A.1 A.2)
      (fun A₁ A₂ hne ↦ 𝒜.pairwiseDisjoint A₁.2 A₂.2 (Subtype.coe_ne_coe.mpr hne)) x

private theorem norm_cellAvgCLM_le (𝒜 : FiniteCellCollection α) :
    ‖cellAvgCLM (E := E) 𝒜‖ ≤ (1 : ℝ≥0) := LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem hasFiniteRange_cellAvgCLM (𝒜 : FiniteCellCollection α) :
    (cellAvgCLM (E := E) 𝒜).toLinearMap.HasFiniteRange := by
  let V : Submodule ℝ E := Submodule.span ℝ (Set.range fun A : ↥𝒜.cells ↦
    indicatorElem α E A.1 (𝒜.measurable A.1 A.2) (𝒜.lt_top_measure A.1 A.2))
  have : Module.Finite ℝ V := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  have hle : LinearMap.range (cellAvgCLM (E := E) 𝒜).toLinearMap ≤ LinearMap.range V.subtype := by
    rw [Submodule.range_subtype]; rintro _ ⟨x, rfl⟩
    exact Submodule.sum_mem V fun A _ ↦ Submodule.smul_mem V _ (Submodule.subset_span ⟨A, rfl⟩)
  change (LinearMap.range (cellAvgCLM (E := E) 𝒜).toLinearMap).FG
  have hmap := (IsNoetherian.noetherian
    ((LinearMap.range (cellAvgCLM (E := E) 𝒜).toLinearMap).comap V.subtype)).map V.subtype
  rwa [Submodule.map_comap_eq_self hle] at hmap

private theorem cellAvgCLM_indicatorElem_of_le {𝒜 𝒜' : FiniteCellCollection α} (hle : 𝒜 ≤ 𝒜')
    {A : Set α.Elem} (hA : A ∈ 𝒜.cells) :
    cellAvgCLM (E := E) 𝒜'
      (indicatorElem α E A (𝒜.measurable A hA) (𝒜.lt_top_measure A hA)) =
      indicatorElem α E A (𝒜.measurable A hA) (𝒜.lt_top_measure A hA) := by
  classical
  obtain ⟨S, hS, hAS⟩ := hle A hA
  change ∑ B ∈ 𝒜'.cells.attach, _ = _
  let eA := indicatorElem α E A (𝒜.measurable A hA) (𝒜.lt_top_measure A hA)
  have hL0 : ⇑(BanachFunctionSpace.toL0 eA) =ᵐ[α.measure]
      (⋃ C ∈ S, C).indicator fun _ ↦ (1 : ℝ) := by
    rw [toL0_indicatorElem]
    filter_upwards [AEEqFun.coeFn_mk (A.indicator fun _ ↦ (1 : ℝ)) _, hAS.mem_iff] with t h1 hmem
    rw [h1]; by_cases htA : t ∈ A
    · rw [Set.indicator_of_mem htA, Set.indicator_of_mem (hmem.mp htA)]
    · rw [Set.indicator_of_notMem htA, Set.indicator_of_notMem (mt hmem.mpr htA)]
  have hterm (B : ↥𝒜'.cells) :
      ((α.measure.real B.1)⁻¹ * ∫ t in B.1, BanachFunctionSpace.toL0 eA t ∂α.measure) •
        indicatorElem α E B.1 (𝒜'.measurable B.1 B.2) (𝒜'.lt_top_measure B.1 B.2) =
      if B.1 ∈ S then
        indicatorElem α E B.1 (𝒜'.measurable B.1 B.2) (𝒜'.lt_top_measure B.1 B.2) else 0 := by
    split_ifs with hBS
    · have hBne : α.measure.real B.1 ≠ 0 :=
        (ENNReal.toReal_pos (𝒜'.pos_measure B.1 B.2).ne' (𝒜'.lt_top_measure B.1 B.2).ne).ne'
      rw [integral_congr_ae (by
          filter_upwards [ae_restrict_of_ae hL0, ae_restrict_mem (𝒜'.measurable B.1 B.2)]
            with t ht1 htB
          rw [ht1, Set.indicator_of_mem (mem_iUnion₂.mpr ⟨B.1, hBS, htB⟩)] :
          ∀ᵐ t ∂α.measure.restrict B.1, BanachFunctionSpace.toL0 eA t = 1),
        setIntegral_const, smul_eq_mul, mul_one, inv_mul_cancel₀ hBne, one_smul]
    · rw [integral_congr_ae (by
          filter_upwards [ae_restrict_of_ae hL0, ae_restrict_mem (𝒜'.measurable B.1 B.2)]
            with t ht1 htB
          rw [ht1, Set.indicator_of_notMem]; rintro ⟨_, ⟨C, rfl⟩, _, ⟨hCS, rfl⟩, htC⟩
          exact Set.disjoint_left.mp
            (𝒜'.pairwiseDisjoint B.2 (hS hCS) fun h ↦ hBS (h ▸ hCS)) htB htC :
          ∀ᵐ t ∂α.measure.restrict B.1, BanachFunctionSpace.toL0 eA t = 0),
        integral_zero, mul_zero, zero_smul]
  rw [Finset.sum_congr rfl fun B _ ↦ hterm B]
  apply BanachFunctionSpace.toL0_injective (α := α)
  rw [map_sum, toL0_indicatorElem]; apply AEEqFun.ext
  filter_upwards [coeFn_sum α 𝒜'.cells.attach (fun B ↦ BanachFunctionSpace.toL0 (α := α)
      (if B.1 ∈ S then
        indicatorElem α E B.1 (𝒜'.measurable B.1 B.2) (𝒜'.lt_top_measure B.1 B.2) else 0)),
    ae_all_iff.mpr fun B : ↥𝒜'.cells ↦ AEEqFun.coeFn_mk (B.1.indicator fun _ ↦ (1 : ℝ))
      (aestronglyMeasurable_const.indicator (𝒜'.measurable B.1 B.2)),
    AEEqFun.coeFn_zero (α := α.Elem) (β := ℝ) (μ := α.measure),
    AEEqFun.coeFn_mk (A.indicator fun _ ↦ (1 : ℝ))
      (aestronglyMeasurable_const.indicator (𝒜.measurable A hA)),
    hAS.mem_iff] with t hsum hBmk h0mk hAmk hmem
  rw [hsum, hAmk, show (∑ B ∈ 𝒜'.cells.attach, BanachFunctionSpace.toL0 (α := α)
      (if B.1 ∈ S then
        indicatorElem α E B.1 (𝒜'.measurable B.1 B.2) (𝒜'.lt_top_measure B.1 B.2) else 0) t) =
    ∑ B ∈ 𝒜'.cells.attach, if B.1 ∈ S ∧ t ∈ B.1 then (1 : ℝ) else 0 from
    Finset.sum_congr rfl fun B _ ↦ by
      by_cases hBS : B.1 ∈ S
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hBS).elim), toL0_indicatorElem, hBmk B]
        by_cases htB : t ∈ B.1 <;> simp [hBS, htB]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hBS h).elim), map_zero, h0mk, Pi.zero_apply]; simp [hBS]]
  by_cases htA : t ∈ A
  · obtain ⟨C, hCS, htC⟩ := mem_iUnion₂.mp (hmem.mp htA)
    rw [Set.indicator_of_mem htA, Finset.sum_eq_single ⟨C, hS hCS⟩]
    · simp [hCS, htC]
    · intro B _ hne; simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]
      exact fun _ htB ↦ Set.disjoint_left.mp
        (𝒜'.pairwiseDisjoint B.2 (hS hCS) (Subtype.coe_ne_coe.mpr hne)) htB htC
    · exact fun h ↦ (h (Finset.mem_attach _ _)).elim
  · rw [Set.indicator_of_notMem htA]; refine Finset.sum_eq_zero fun B _ ↦ ?_
    simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]
    exact fun hBS htB ↦ htA (hmem.mpr (mem_iUnion₂.mpr ⟨B.1, hBS, htB⟩))

private theorem cell_approx_seq_data (hOC : IsOrderContinuous α E) (x : E) :
    ∃ xn : ℕ → E, Tendsto xn atTop (𝓝 x) ∧
      ∀ n, ∃ 𝒜 : FiniteCellCollection α, ∀ 𝒜' ≥ 𝒜, cellAvgCLM (E := E) 𝒜' (xn n) = xn n := by
  classical
  let Sn (n : ℕ) : Set α.Elem := Subtype.val ⁻¹' Set.Iio ((n : ℝ) + 1)
  have hSn_m (n : ℕ) : MeasurableSet (Sn n) := measurable_subtype_coe measurableSet_Iio
  have hSn_f (n : ℕ) : α.measure (Sn n) < ⊤ := α.measure_preimage_Iio_lt_top _
  let fx : α.Elem → ℝ := BanachFunctionSpace.toL0 x
  have hfx_m : Measurable fx := (BanachFunctionSpace.toL0 x).measurable
  let gn (n : ℕ) : SimpleFunc α.Elem ℝ := (approxSimpleFunc fx n).restrict (Sn n)
  have hgn_eval (n : ℕ) (t : α.Elem) : gn n t = (Sn n).indicator (approxSimpleFunc fx n) t :=
    SimpleFunc.restrict_apply _ (hSn_m n) t
  have hgn_dom (n : ℕ) (t : α.Elem) : |gn n t| ≤ |fx t| := by
    rw [hgn_eval]; by_cases ht : t ∈ Sn n
    · rw [Set.indicator_of_mem ht]; exact abs_approxSimpleFunc_le hfx_m n t
    · rw [Set.indicator_of_notMem ht, abs_zero]; exact abs_nonneg _
  have hgn_lim (t : α.Elem) : Tendsto (fun n ↦ gn n t) atTop (𝓝 (fx t)) := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t : ℝ)
    refine (tendsto_approxSimpleFunc hfx_m t).congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    rw [hgn_eval, Set.indicator_of_mem (hN₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hn))]
  let 𝒜₀ : FiniteCellCollection α := Classical.arbitrary _
  let posVals (n : ℕ) : Finset ℝ :=
    ((gn n).range.erase 0).filter fun c ↦ 0 < α.measure (Sn n ∩ gn n ⁻¹' {c})
  let cellOf (n : ℕ) (c : ℝ) : Set α.Elem := Sn n ∩ gn n ⁻¹' {c}
  let hmCell (n : ℕ) (c : ℝ) : MeasurableSet (cellOf n c) :=
    (hSn_m n).inter ((gn n).measurableSet_fiber c)
  let xn (n : ℕ) : E := ∑ c ∈ (posVals n).attach, c.1 • indicatorElem α E (cellOf n c.1)
    (hmCell n c.1) ((measure_mono inter_subset_left).trans_lt (hSn_f n))
  have hxn_L0 (n : ℕ) : ⇑(BanachFunctionSpace.toL0 (α := α) (xn n)) =ᵐ[α.measure] gn n := by
    let mkCell (c : ℝ) : α.Elem →ₘ[α.measure] ℝ :=
      AEEqFun.mk ((cellOf n c).indicator fun _ ↦ (1 : ℝ))
        (aestronglyMeasurable_const.indicator (hmCell n c))
    rw [show BanachFunctionSpace.toL0 (α := α) (xn n) = ∑ c ∈ (posVals n).attach, c.1 • mkCell c.1
      by simp [xn, mkCell, map_sum, toL0_indicatorElem]]
    have hnull_list : ∀ᵐ t ∂α.measure,
        ∀ c ∈ ((gn n).range.erase 0 : Set ℝ), c ∉ posVals n → t ∉ cellOf n c := by
      rw [ae_ball_iff ((gn n).range.erase 0).finite_toSet.countable]; intro c hc_mem
      by_cases hcp : c ∈ posVals n
      · exact Eventually.of_forall fun _ hc' ↦ (hc' hcp).elim
      · exact (measure_eq_zero_iff_ae_notMem.mp (le_antisymm
          (not_lt.mp fun hp ↦ hcp (Finset.mem_filter.mpr ⟨hc_mem, hp⟩)) zero_le)).mono
            fun _ ht _ ↦ ht
    have hterm_ae (c : ↥(posVals n)) :
        ⇑(c.1 • mkCell c.1) =ᵐ[α.measure] fun t ↦ if t ∈ cellOf n c.1 then c.1 else 0 := by
      filter_upwards [AEEqFun.coeFn_smul c.1 (mkCell c.1),
        AEEqFun.coeFn_mk ((cellOf n c.1).indicator fun _ ↦ (1 : ℝ))
          (aestronglyMeasurable_const.indicator (hmCell n c.1))] with t hsm hmk
      rw [hsm, Pi.smul_apply, smul_eq_mul, hmk]
      by_cases ht : t ∈ cellOf n c.1 <;> simp [ht]
    filter_upwards [coeFn_sum α (posVals n).attach (fun c ↦ c.1 • mkCell c.1),
      ae_all_iff.mpr hterm_ae, hnull_list] with t hsum hterm hnull
    rw [hsum, Finset.sum_congr rfl fun c _ ↦ hterm c]
    by_cases htSn : t ∈ Sn n
    · by_cases hgz : gn n t = 0
      · rw [hgz]; refine Finset.sum_eq_zero fun c _ ↦ ?_
        simp only [ite_eq_right_iff]; intro htc
        exact ((Finset.mem_erase.mp (Finset.mem_filter.mp c.2).1).1 (htc.2.symm.trans hgz)).elim
      · by_cases hcp : gn n t ∈ posVals n
        · rw [Finset.sum_eq_single ⟨gn n t, hcp⟩,
            ite_eq_left_iff.mpr (fun h ↦ (h ⟨htSn, rfl⟩).elim)]
          · intro c _ hne; simp only [ite_eq_right_iff]
            exact fun htc ↦ (hne (Subtype.ext htc.2.symm)).elim
          · exact fun h ↦ (h (Finset.mem_attach _ _)).elim
        · exact (hnull (gn n t) (Finset.mem_erase.mpr ⟨hgz, (gn n).mem_range_self t⟩)
            hcp ⟨htSn, rfl⟩).elim
    · rw [hgn_eval, Set.indicator_of_notMem htSn]; refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp only [ite_eq_right_iff]; exact fun htc ↦ (htSn htc.1).elim
  refine ⟨xn, hOC.tendsto_of_ae_tendsto (y := x)
    (fun n ↦ (hxn_L0 n).mono fun t ht ↦ ht ▸ hgn_dom n t) ?_, fun n ↦ ?_⟩
  · filter_upwards [ae_all_iff.mpr hxn_L0] with t ht
    exact (hgn_lim t).congr fun n ↦ (ht n).symm
  · by_cases hemp : (posVals n).Nonempty
    · refine ⟨{ cells := (posVals n).image (cellOf n)
                measurable := fun C hC ↦ by
                  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hC; exact hmCell n c
                pos_measure := fun C hC ↦ by
                  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hC; exact (Finset.mem_filter.mp hc).2
                lt_top_measure := fun C hC ↦ by
                  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hC
                  exact (measure_mono inter_subset_left).trans_lt (hSn_f n)
                pairwiseDisjoint := fun C₁ hC₁ C₂ hC₂ hne ↦ by
                  obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hC₁
                  obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hC₂
                  exact Set.disjoint_left.mpr fun _ ht₁ ht₂ ↦
                    hne (congrArg (cellOf n) (ht₁.2.symm.trans ht₂.2)) }, fun 𝒜' hle ↦ ?_⟩
      dsimp only [xn]; rw [map_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_smul, cellAvgCLM_indicatorElem_of_le hle (Finset.mem_image_of_mem (cellOf n) c.2)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact ⟨𝒜₀, fun _ _ ↦ by
        dsimp only [xn]; rw [hemp, Finset.attach_empty, Finset.sum_empty, map_zero]⟩

/-- Every order continuous symmetric Banach function space on $I = [0, \alpha)$ possesses the
metric approximation property. -/
theorem hasMetricApproximationProperty_of_isOrderContinuous (hOC : IsOrderContinuous α E) :
    TauCeti.HasMetricApproximationProperty ℝ E := by
  rw [TauCeti.hasMetricApproximationProperty_iff]
  refine TauCeti.HasBoundedApproximationPropertyWith.of_tendsto (l := atTop)
    (cellAvgCLM (α := α) (E := E)) hasFiniteRange_cellAvgCLM norm_cellAvgCLM_le fun x ↦ ?_
  obtain ⟨xn, hxn_tendsto, hex_fix⟩ := cell_approx_seq_data hOC x
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hxn_tendsto (ε / 2) (half_pos hε)
  obtain ⟨𝒜, h𝒜⟩ := hex_fix n
  refine eventually_atTop.mpr ⟨𝒜, fun 𝒜' hle ↦ ?_⟩; rw [dist_eq_norm]
  have h1 : cellAvgCLM (E := E) 𝒜' x - x =
      cellAvgCLM (E := E) 𝒜' (x - xn n) + (xn n - x) := by rw [map_sub, h𝒜 𝒜' hle]; abel
  have hdist : ‖x - xn n‖ < ε / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hn n le_rfl
  have hT_le : ‖cellAvgCLM (E := E) 𝒜' (x - xn n)‖ ≤ ‖x - xn n‖ :=
    ((cellAvgCLM (E := E) 𝒜').le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast norm_cellAvgCLM_le 𝒜')
        (norm_nonneg _)).trans_eq (one_mul _))
  calc ‖cellAvgCLM (E := E) 𝒜' x - x‖
      ≤ ‖cellAvgCLM (E := E) 𝒜' (x - xn n)‖ + ‖xn n - x‖ := h1 ▸ norm_add_le _ _
    _ ≤ ‖x - xn n‖ + ‖x - xn n‖ := by rw [norm_sub_rev (xn n) x]; gcongr
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

end MetricApproximation

end Papers.arxiv_2112_00349
