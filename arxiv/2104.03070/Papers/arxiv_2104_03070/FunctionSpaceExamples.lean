module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Değirmen, "Some Fixed-Circle Results
   in C-Algebra Valued Metric Spaces", arXiv:2104.03070 (v1), https://arxiv.org/abs/2104.03070.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.CStarMetricExt
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2104_03070.FixedCircleExistence
public import TauCeti.MeasureTheory.Function.Lp.Multiplication
import Mathlib.Data.Rat.Denumerable
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Function-Space Examples of $C^*$-Algebra Valued Metrics and Fixed Circles

This module formalizes the $L^\infty / \mathcal{B}(L^2)$ function-space examples (Examples 1, 5,
and 10) from Nilay Değirmen, *Some Fixed-Circle Results in $C^*$-Algebra Valued Metric Spaces*
(`arXiv:2104.03070v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Example 1** (`linftyOperatorMetric`, `linftyOperatorMetric_induced_dist_eq`,
  `linftyOperatorMetric_uniformSpace_eq`, `linftyOperatorMetric_completeSpace`): on any
  $\sigma$-finite measure space $(X, \mu)$,
  $d(f, g) = M_{|f - g|} \in \mathcal{B}(L^2(\mu; \mathbb{C}))$ defines a $C^*$-algebra valued
  metric on $L^\infty(\mu; \mathbb{R})$ whose induced metric agrees with the $L^\infty$ norm
  $\|f - g\|$ and is complete.
- **Example 5** (`example5Center`, `example5Radius`, `example5_mem_circle_iff`,
  `example5Witness`, `example5Witness_mem_circle`, `example5Witness_ne_center`): on
  $E = [0, 1]$ with Lebesgue measure, explicit characterization and nontrivial element of the
  circle $C_{f, \pi_h}^{C^*}$ centered at $f = \chi_{[1/2, 1]}$ of radius
  $\pi_h = \mathrm{id}_{L^2([0, 1])}$.
- **Example 10** (`example10OffCircle`, `example10Map`, `example10Map_satisfies_caristi_radial`,
  `example10Map_satisfies_non_interior`, `example10Map_isFixedCircle`, `example10Map_ne_id`):
  an explicit non-identity self-mapping on $L^\infty([0, 1])$ satisfying the Caristi-type radial
  conditions of Theorem 5 and fixing the circle $C_{f, \pi_h}^{C^*}$.

## Source correspondence

- `main.tex`, lines 210–229 (Example 1, citing Ma–Jiang 2014):
  `ofRealAbsSubLp`, `linftyOperatorMetric`, `linftyOperatorMetric_induced_dist_eq`,
  `linftyOperatorMetric_uniformSpace_eq`, `linftyOperatorMetric_completeSpace`.
- `main.tex`, lines 474–682 (Example 5):
  `unitIntervalSet`, `unitIntervalMeasure`, `example5Center`, `example5RadiusFun`,
  `example5Radius`, `example5_mem_circle_iff`, `example5WitnessFun`, `example5Witness`,
  `example5Witness_mem_circle`, `example5Witness_ne_center`.
- `main.tex`, lines 1040–1087 (Example 10):
  `example10OffCircle`, `example10Map`, `example10Map_satisfies_caristi_radial`,
  `example10Map_satisfies_non_interior`, `example10Map_isFixedCircle`, `example10Map_ne_id`.
-/

public section

namespace Papers.arxiv_2104_03070

open scoped ENNReal
open CStarMetric MeasureTheory

section Example1

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem memLp_ofReal_abs_sub (f g : Lp ℝ ⊤ μ) :
    MemLp (fun x ↦ ((|f x - g x| : ℝ) : ℂ)) ∞ μ := by
  have hae : AEStronglyMeasurable (fun x ↦ ((|f x - g x| : ℝ) : ℂ)) μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (continuous_abs.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable f).sub (Lp.aestronglyMeasurable g)))
  refine memLp_top_of_bound hae (‖f‖ + ‖g‖) ?_
  filter_upwards [Lp.ae_norm_le_norm_top f, Lp.ae_norm_le_norm_top g] with x hfx hgx
  rw [Complex.norm_real, Real.norm_eq_abs, abs_abs]
  rw [Real.norm_eq_abs] at hfx hgx
  exact (abs_sub _ _).trans (add_le_add hfx hgx)

/-- The complex-valued $L^\infty$ element representing $|f - g|$ for
$f, g \in L^\infty(\mu; \mathbb{R})$. -/
noncomputable def ofRealAbsSubLp (f g : Lp ℝ ⊤ μ) : Lp ℂ ⊤ μ :=
  (memLp_ofReal_abs_sub f g).toLp (fun x ↦ ((|f x - g x| : ℝ) : ℂ))

/-- Pointwise a.e. evaluation of `ofRealAbsSubLp`. -/
theorem ofRealAbsSubLp_ae (f g : Lp ℝ ⊤ μ) :
    ofRealAbsSubLp f g =ᵐ[μ] fun x ↦ ((|f x - g x| : ℝ) : ℂ) :=
  (memLp_ofReal_abs_sub f g).coeFn_toLp

/-- `ofRealAbsSubLp f f` vanishes. -/
@[simp]
theorem ofRealAbsSubLp_self (f : Lp ℝ ⊤ μ) : ofRealAbsSubLp f f = 0 := by
  ext
  filter_upwards [ofRealAbsSubLp_ae f f, Lp.coeFn_zero ℂ ⊤ μ] with x hx hz
  change ofRealAbsSubLp f f x = (0 : Lp ℂ ⊤ μ) x
  rw [hx, hz, Pi.zero_apply, sub_self, abs_zero, Complex.ofReal_zero]

/-- Symmetry of `ofRealAbsSubLp`. -/
theorem ofRealAbsSubLp_symm (f g : Lp ℝ ⊤ μ) :
    ofRealAbsSubLp f g = ofRealAbsSubLp g f := by
  ext
  filter_upwards [ofRealAbsSubLp_ae f g, ofRealAbsSubLp_ae g f] with x hfg hgf
  rw [hfg, hgf, abs_sub_comm]

/-- The $L^\infty$ norm of `ofRealAbsSubLp f g` equals `‖f - g‖`. -/
@[simp]
theorem norm_ofRealAbsSubLp (f g : Lp ℝ ⊤ μ) :
    ‖ofRealAbsSubLp f g‖ = ‖f - g‖ := by
  refine le_antisymm ?_ ?_
  · refine Lp.norm_top_le_of_ae_bound (norm_nonneg (f - g)) ?_
    filter_upwards [ofRealAbsSubLp_ae f g, Lp.coeFn_sub f g,
      Lp.ae_norm_le_norm_top (f - g)] with x hfg hsub hle
    have hsub' : (f - g) x = f x - g x := hsub
    rw [hsub'] at hle
    simpa [hfg] using hle
  · refine Lp.norm_top_le_of_ae_bound (norm_nonneg (ofRealAbsSubLp f g)) ?_
    filter_upwards [ofRealAbsSubLp_ae f g, Lp.coeFn_sub f g,
      Lp.ae_norm_le_norm_top (ofRealAbsSubLp f g)] with x hfg hsub hle
    have hsub' : (f - g) x = f x - g x := hsub
    rw [hsub']
    simpa [hfg] using hle

private theorem memLp_sqrt_re_of_ae_nonneg {a : Lp ℂ ⊤ μ}
    (hre : ∀ᵐ x ∂μ, 0 ≤ (a x).re) :
    MemLp (fun x ↦ (Real.sqrt (a x).re : ℂ)) ∞ μ := by
  have hae : AEStronglyMeasurable (fun x ↦ (Real.sqrt (a x).re : ℂ)) μ :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable a)))
  refine memLp_top_of_bound hae (Real.sqrt ‖a‖) ?_
  filter_upwards [Lp.ae_norm_le_norm_top a, hre] with x hax hrex
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hax))

private theorem multiplicationOperator_nonneg_of_ae_real_nonneg (a : Lp ℂ ⊤ μ)
    (hre : ∀ᵐ x ∂μ, 0 ≤ (a x).re) (him : ∀ᵐ x ∂μ, (a x).im = 0) :
    (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ≤ Lp.multiplicationOperator a := by
  set b : Lp ℂ ⊤ μ :=
    (memLp_sqrt_re_of_ae_nonneg hre).toLp (fun x ↦ (Real.sqrt (a x).re : ℂ))
  have hb_ae : b =ᵐ[μ] fun x ↦ (Real.sqrt (a x).re : ℂ) :=
    (memLp_sqrt_re_of_ae_nonneg hre).coeFn_toLp
  have hsq : star b * b = a := by
    ext
    filter_upwards [Lp.coeFn_mul (star b) b, Lp.coeFn_star b, hb_ae, hre, him] with
      x hmul hstar hb hrex himx
    change (star b * b) x = a x
    rw [hmul, Pi.mul_apply, hstar, Pi.star_apply, hb]
    simp only [RCLike.star_def, Complex.conj_ofReal]
    norm_cast
    rw [Real.mul_self_sqrt hrex]
    exact Complex.ext rfl himx.symm
  have hop :
      Lp.multiplicationOperator (E := ℂ) a =
        star (Lp.multiplicationOperator (E := ℂ) b) * Lp.multiplicationOperator (E := ℂ) b := by
    rw [← hsq, ← Lp.multiplicationOperator_comp_multiplicationOperator,
      ← ContinuousLinearMap.mul_def, ContinuousLinearMap.star_eq_adjoint,
      Lp.adjoint_multiplicationOperator]
  rw [hop]
  exact star_mul_self_nonneg _

private theorem multiplicationOperator_le_of_ae_real_le (a c : Lp ℂ ⊤ μ)
    (hima : ∀ᵐ x ∂μ, (a x).im = 0) (himc : ∀ᵐ x ∂μ, (c x).im = 0)
    (hle : ∀ᵐ x ∂μ, (a x).re ≤ (c x).re) :
    Lp.multiplicationOperator (E := ℂ) a ≤ Lp.multiplicationOperator (E := ℂ) c := by
  have hnonneg :
      (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) ≤ Lp.multiplicationOperator (c - a) := by
    refine multiplicationOperator_nonneg_of_ae_real_nonneg (c - a) ?_ ?_
    · filter_upwards [Lp.coeFn_sub c a, hle] with x hsub hlex
      have hval : (c - a) x = c x - a x := hsub
      rw [hval, Complex.sub_re]
      linarith
    · filter_upwards [Lp.coeFn_sub c a, hima, himc] with x hsub himax himcx
      have hval : (c - a) x = c x - a x := hsub
      rw [hval, Complex.sub_im, himcx, himax, sub_zero]
  have hsub_op :
      Lp.multiplicationOperator (E := ℂ) (c - a) =
        Lp.multiplicationOperator (E := ℂ) c - Lp.multiplicationOperator (E := ℂ) a := by
    rw [sub_eq_add_neg, Lp.multiplicationOperator_add, ← neg_one_smul ℂ a,
      Lp.multiplicationOperator_smul, neg_one_smul, ← sub_eq_add_neg]
  rw [hsub_op] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- **Example 1**: On any $\sigma$-finite measure space $(X, \mu)$, the multiplication-operator
distance $d(f, g) = M_{|f - g|} \in \mathcal{B}(L^2(\mu; \mathbb{C}))$ endows
$L^\infty(\mu; \mathbb{R})$ with a $C^*$-algebra valued metric space structure. -/
@[expose]
noncomputable def linftyOperatorMetric (μ : Measure α) [SigmaFinite μ] :
    CStarValuedMetricSpace (Lp ℝ ⊤ μ) (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) where
  dist f g := Lp.multiplicationOperator (ofRealAbsSubLp f g)
  dist_nonneg f g := by
    refine multiplicationOperator_nonneg_of_ae_real_nonneg _ ?_ ?_
    · filter_upwards [ofRealAbsSubLp_ae f g] with x hx
      simp [hx]
    · filter_upwards [ofRealAbsSubLp_ae f g] with x hx
      simp [hx]
  dist_self f := by
    simp [Lp.multiplicationOperator_zero]
  eq_of_dist_eq_zero {f g} h := by
    have hnorm : ‖ofRealAbsSubLp f g‖ = 0 := by
      rw [← Lp.norm_multiplicationOperator (E := ℂ) (μ := μ), h, norm_zero]
    have habs : ofRealAbsSubLp f g = 0 := norm_eq_zero.mp hnorm
    ext
    filter_upwards [ofRealAbsSubLp_ae f g, Lp.coeFn_zero ℂ ⊤ μ] with x hfg hz
    have hval : ((|f x - g x| : ℝ) : ℂ) = 0 := by
      rw [← hfg, habs, hz, Pi.zero_apply]
    have habs0 : |f x - g x| = 0 := Complex.ofReal_eq_zero.mp hval
    exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
  dist_symm f g := by
    rw [ofRealAbsSubLp_symm]
  dist_triangle f g h := by
    rw [← Lp.multiplicationOperator_add]
    refine multiplicationOperator_le_of_ae_real_le _ _ ?_ ?_ ?_
    · filter_upwards [ofRealAbsSubLp_ae f g] with x hx
      simp [hx]
    · filter_upwards [Lp.coeFn_add (ofRealAbsSubLp f h) (ofRealAbsSubLp h g),
        ofRealAbsSubLp_ae f h, ofRealAbsSubLp_ae h g] with x hadd hfh hhg
      have hval : (ofRealAbsSubLp f h + ofRealAbsSubLp h g) x =
          ofRealAbsSubLp f h x + ofRealAbsSubLp h g x := hadd
      rw [hval, hfh, hhg, Complex.add_im, Complex.ofReal_im, Complex.ofReal_im, add_zero]
    · filter_upwards [ofRealAbsSubLp_ae f g,
        Lp.coeFn_add (ofRealAbsSubLp f h) (ofRealAbsSubLp h g),
        ofRealAbsSubLp_ae f h, ofRealAbsSubLp_ae h g] with x hfg hadd hfh hhg
      have hval : (ofRealAbsSubLp f h + ofRealAbsSubLp h g) x =
          ofRealAbsSubLp f h x + ofRealAbsSubLp h g x := hadd
      rw [hfg, hval, hfh, hhg, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
      exact abs_sub_le (f x) (h x) (g x)

/-- Evaluation formula for `linftyOperatorMetric`. -/
@[simp]
theorem linftyOperatorMetric_dist (μ : Measure α) [SigmaFinite μ] (f g : Lp ℝ ⊤ μ) :
    (linftyOperatorMetric μ).dist f g = Lp.multiplicationOperator (ofRealAbsSubLp f g) := rfl

/-- The Kadelburg–Radenović real-valued distance induced by `linftyOperatorMetric` agrees
identically with the $L^\infty$ norm `‖f - g‖`. -/
theorem linftyOperatorMetric_induced_dist_eq (μ : Measure α) [SigmaFinite μ]
    (f g : Lp ℝ ⊤ μ) :
    @Dist.dist (Lp ℝ ⊤ μ) (linftyOperatorMetric μ).inducedMetricSpace.toDist f g = ‖f - g‖ := by
  rw [(linftyOperatorMetric μ).induced_dist_eq, linftyOperatorMetric_dist,
    Lp.norm_multiplicationOperator (E := ℂ) (μ := μ), norm_ofRealAbsSubLp]

/-- The uniform structure induced by `linftyOperatorMetric` coincides with the standard $L^\infty$
uniform structure. -/
theorem linftyOperatorMetric_uniformSpace_eq (μ : Measure α) [SigmaFinite μ] :
    (linftyOperatorMetric μ).inducedMetricSpace.toUniformSpace =
      (inferInstance : UniformSpace (Lp ℝ ⊤ μ)) := by
  let m : MetricSpace (Lp ℝ ⊤ μ) := (linftyOperatorMetric μ).inducedMetricSpace
  let u₀ : UniformSpace (Lp ℝ ⊤ μ) := inferInstance
  refine @UniformSpace.ext (Lp ℝ ⊤ μ) m.toUniformSpace u₀
    (@Filter.ext _ (@uniformity _ m.toUniformSpace) (@uniformity _ u₀) fun s ↦ ?_)
  have h₁ := @Metric.mem_uniformity_dist (Lp ℝ ⊤ μ) m.toPseudoMetricSpace s
  have h₂ := @Metric.mem_uniformity_dist (Lp ℝ ⊤ μ) inferInstance s
  rw [h₁, h₂]
  simp only [m, linftyOperatorMetric_induced_dist_eq μ, dist_eq_norm]

/-- Completeness of $(L^\infty(\mu; \mathbb{R}), \mathcal{B}(L^2(\mu; \mathbb{C})), d)$ in its
induced metric topology (Example 1). -/
theorem linftyOperatorMetric_completeSpace (μ : Measure α) [SigmaFinite μ] :
    @CompleteSpace (Lp ℝ ⊤ μ) (linftyOperatorMetric μ).inducedMetricSpace.toUniformSpace := by
  rw [linftyOperatorMetric_uniformSpace_eq]
  infer_instance

end Example1

section Example5

/-- The closed unit interval $E = [0, 1] \subset \mathbb{R}$ used in Examples 5 and 10. -/
@[expose]
def unitIntervalSet : Set ℝ :=
  Set.Icc (0 : ℝ) 1

/-- Unfolding of `unitIntervalSet`. -/
theorem unitIntervalSet_def : unitIntervalSet = Set.Icc (0 : ℝ) 1 := rfl

/-- Membership characterization for `unitIntervalSet`. -/
@[simp]
theorem mem_unitIntervalSet_iff {x : ℝ} : x ∈ unitIntervalSet ↔ 0 ≤ x ∧ x ≤ 1 := Iff.rfl

/-- Lebesgue measure restricted to $E = [0, 1]$. -/
@[expose]
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict unitIntervalSet

/-- Unfolding of `unitIntervalMeasure`. -/
theorem unitIntervalMeasure_def : unitIntervalMeasure = volume.restrict unitIntervalSet := rfl

/-- `unitIntervalMeasure` is a finite measure on $\mathbb{R}$. -/
instance instIsFiniteMeasureUnitIntervalMeasure : IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def, isFiniteMeasure_restrict, unitIntervalSet_def, Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

/-- Almost every point with respect to `unitIntervalMeasure` lies in $[0, 1]$. -/
theorem ae_mem_unitIntervalSet : ∀ᵐ x ∂unitIntervalMeasure, x ∈ unitIntervalSet :=
  ae_restrict_mem measurableSet_Icc

/-- The center function $f = \chi_{[1/2, 1]} \in L^\infty([0, 1])$ of Example 5. -/
noncomputable def example5Center : Lp ℝ ⊤ unitIntervalMeasure :=
  indicatorConstLp ⊤ (measurableSet_Icc (a := (1 / 2 : ℝ)) (b := 1)) (by simp) (1 : ℝ)

/-- Pointwise a.e. characterization of `example5Center` on $[0, 1]$. -/
theorem example5Center_ae :
    ∀ᵐ x ∂unitIntervalMeasure, example5Center x = if 1 / 2 ≤ x then 1 else 0 := by
  filter_upwards [indicatorConstLp_coeFn (μ := unitIntervalMeasure) (p := ⊤)
      (hs := measurableSet_Icc (a := (1 / 2 : ℝ)) (b := 1)) (hμs := by simp) (c := (1 : ℝ)),
    ae_mem_unitIntervalSet] with x hx hmem
  change indicatorConstLp ⊤
    (measurableSet_Icc (a := (1 / 2 : ℝ)) (b := 1)) (by simp) (1 : ℝ) x = _
  rw [hx]
  by_cases hhalf : 1 / 2 ≤ x
  · have hmem' : x ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hhalf, hmem.2⟩
    rw [Set.indicator_of_mem hmem', ite_eq_left_iff.mpr (fun h ↦ absurd hhalf h)]
  · have hmem' : x ∉ Set.Icc (1 / 2 : ℝ) 1 := fun h ↦ hhalf h.1
    rw [Set.indicator_of_notMem hmem', ite_eq_right_iff.mpr (fun h ↦ absurd h hhalf)]

/-- The extended-real-valued function $h$ of Example 5, equal to $1$ on
$(\mathbb{R} \setminus \mathbb{Q}) \cap [0, 1]$ and $\infty$ on $\mathbb{Q} \cap [0, 1]$. -/
noncomputable def example5RadiusFun (x : ℝ) : EReal :=
  @ite _ (x ∈ (Set.univ \ Set.range ((↑) : ℚ → ℝ)) ∩ unitIntervalSet) (Classical.propDecidable _)
    (1 : EReal)
    (@ite _ (x ∈ Set.range ((↑) : ℚ → ℝ) ∩ unitIntervalSet) (Classical.propDecidable _)
      (⊤ : EReal) (0 : EReal))

/-- Since $\mathbb{Q} \cap [0, 1]$ is Lebesgue-null, `example5RadiusFun` equals $1$ a.e. on
$[0, 1]$. -/
theorem example5RadiusFun_ae_eq_one :
    ∀ᵐ x ∂unitIntervalMeasure, example5RadiusFun x = 1 := by
  have hrat_null : volume (Set.range ((↑) : ℚ → ℝ)) = 0 :=
    (Set.countable_range _).measure_zero volume
  have hrat_null_res : unitIntervalMeasure (Set.range ((↑) : ℚ → ℝ)) = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans hrat_null.le) bot_le
  have hae_not_rat : ∀ᵐ x ∂unitIntervalMeasure, x ∉ Set.range ((↑) : ℚ → ℝ) := by
    rw [ae_iff]
    convert hrat_null_res using 2
    ext x
    simp
  filter_upwards [ae_mem_unitIntervalSet, hae_not_rat] with x hmem hnotrat
  have hmem_left : x ∈ (Set.univ \ Set.range ((↑) : ℚ → ℝ)) ∩ unitIntervalSet :=
    ⟨⟨Set.mem_univ x, hnotrat⟩, hmem⟩
  simp [example5RadiusFun, hmem_left]

/-- The operator radius $r = \pi_h = \mathrm{id}_{L^2([0, 1])} \in \mathcal{B}(L^2([0, 1]))$ of
Example 5. -/
@[expose]
noncomputable def example5Radius :
    Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure :=
  ContinuousLinearMap.id ℂ (Lp ℂ 2 unitIntervalMeasure)

/-- Unfolding of `example5Radius`. -/
theorem example5Radius_def :
    example5Radius = ContinuousLinearMap.id ℂ (Lp ℂ 2 unitIntervalMeasure) := rfl

/-- `example5Radius` is the multiplication operator by the $L^\infty$ class $1$ of $h$. -/
theorem example5Radius_eq_multiplicationOperator_const_one :
    example5Radius =
      Lp.multiplicationOperator (Lp.const ⊤ unitIntervalMeasure (1 : ℂ)) := by
  rw [Lp.multiplicationOperator_const, one_smul, example5Radius_def]

/-- Positivity of `example5Radius` in $\mathcal{B}(L^2([0, 1]))_+$. -/
theorem example5Radius_nonneg : 0 ≤ example5Radius := by
  have hstar :
      star (1 : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure) *
        (1 : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure) = example5Radius := by
    rw [star_one, one_mul]
    rfl
  rw [← hstar]
  exact star_mul_self_nonneg _

/-- **Example 5 (circle characterization)**: an element $g \in L^\infty([0, 1])$ lies on
$C_{f, \pi_h}^{C^*}$ if and only if $g(x) \in \{1, -1\}$ a.e. on $[0, 1/2)$ and
$g(x) \in \{2, 0\}$ a.e. on $[1/2, 1]$. -/
theorem example5_mem_circle_iff (g : Lp ℝ ⊤ unitIntervalMeasure) :
    g ∈ (linftyOperatorMetric unitIntervalMeasure).circle example5Center example5Radius ↔
      (∀ᵐ x ∂unitIntervalMeasure, x < 1 / 2 → g x = 1 ∨ g x = -1) ∧
      (∀ᵐ x ∂unitIntervalMeasure, 1 / 2 ≤ x → g x = 2 ∨ g x = 0) := by
  rw [CStarValuedMetricSpace.mem_circle_iff, linftyOperatorMetric_dist,
    example5Radius_eq_multiplicationOperator_const_one]
  constructor
  · intro hop
    have hnorm : ‖ofRealAbsSubLp g example5Center - Lp.const ⊤ unitIntervalMeasure 1‖ = 0 := by
      rw [← Lp.norm_multiplicationOperator (E := ℂ) (μ := unitIntervalMeasure),
        sub_eq_add_neg, Lp.multiplicationOperator_add, ← neg_one_smul ℂ _,
        Lp.multiplicationOperator_smul, neg_one_smul, ← sub_eq_add_neg, hop, sub_self, norm_zero]
    have heq : ofRealAbsSubLp g example5Center = Lp.const ⊤ unitIntervalMeasure 1 :=
      sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    have hae_abs : ∀ᵐ x ∂unitIntervalMeasure, |g x - example5Center x| = 1 := by
      filter_upwards [ofRealAbsSubLp_ae g example5Center,
        Lp.coeFn_const (μ := unitIntervalMeasure) ⊤ (1 : ℂ)] with x hfg h1
      have hc : ((|g x - example5Center x| : ℝ) : ℂ) = 1 := by
        rw [← hfg, heq, h1, Function.const_apply]
      exact Complex.ofReal_eq_one.mp hc
    refine ⟨?_, ?_⟩
    · filter_upwards [hae_abs, example5Center_ae] with x habs hf hlt
      have hnot : ¬ (1 / 2 ≤ x) := not_le.mpr hlt
      rw [hf, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), sub_zero,
        abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at habs
      exact habs
    · filter_upwards [hae_abs, example5Center_ae] with x habs hf hge
      rw [hf, ite_eq_left_iff.mpr (fun h ↦ absurd hge h),
        abs_eq (by norm_num : (0 : ℝ) ≤ 1)] at habs
      rcases habs with hpos | hneg
      · left; linarith
      · right; linarith
  · rintro ⟨hleft, hright⟩
    suffices h : ofRealAbsSubLp g example5Center = Lp.const ⊤ unitIntervalMeasure 1 by
      rw [h]
    ext
    filter_upwards [ofRealAbsSubLp_ae g example5Center,
      Lp.coeFn_const (μ := unitIntervalMeasure) ⊤ (1 : ℂ),
      example5Center_ae, hleft, hright] with x hfg h1 hf hl hr
    rw [hfg, h1, Function.const_apply]
    norm_cast
    by_cases hge : 1 / 2 ≤ x
    · rw [hf, ite_eq_left_iff.mpr (fun h ↦ absurd hge h)]
      rcases hr hge with h2 | h0
      · rw [h2]; norm_num
      · rw [h0]; norm_num
    · rw [hf, ite_eq_right_iff.mpr (fun h ↦ absurd h hge), sub_zero]
      rcases hl (not_le.mp hge) with hpos | hneg
      · rw [hpos]; norm_num
      · rw [hneg]; norm_num

/-- The explicit representative function of the witness $g \in C_{f, \pi_h}^{C^*}$ in
Example 5, matching $g$ on all irrationals in $[0, 1]$ and bounded on $\mathbb{Q} \cap [0, 1]$. -/
noncomputable def example5WitnessFun (x : ℝ) : ℝ :=
  if x < 1 / 7 then 1
  else if x = 1 / 7 then 0
  else if x < 1 / 2 then -1
  else if x < 99 / 100 then 2
  else 0

private theorem memLp_example5WitnessFun :
    MemLp example5WitnessFun ∞ unitIntervalMeasure := by
  have hm : Measurable example5WitnessFun := by
    unfold example5WitnessFun
    refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
    refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
    refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  refine memLp_top_of_bound hm.aestronglyMeasurable 2 (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [example5WitnessFun, Real.norm_eq_abs]
  split_ifs <;> norm_num

/-- The explicit element $g \in L^\infty([0, 1])$ constructed in Example 5. -/
noncomputable def example5Witness : Lp ℝ ⊤ unitIntervalMeasure :=
  memLp_example5WitnessFun.toLp example5WitnessFun

/-- Pointwise a.e. evaluation of `example5Witness`. -/
theorem example5Witness_ae :
    example5Witness =ᵐ[unitIntervalMeasure] example5WitnessFun :=
  memLp_example5WitnessFun.coeFn_toLp

/-- **Example 5 (explicit circle element)**: `example5Witness` lies in $C_{f, \pi_h}^{C^*}$. -/
theorem example5Witness_mem_circle :
    example5Witness ∈ (linftyOperatorMetric unitIntervalMeasure).circle
      example5Center example5Radius := by
  rw [example5_mem_circle_iff]
  have hsingle : volume ({(1 / 7 : ℝ)} : Set ℝ) = 0 :=
    (Set.countable_singleton (1 / 7 : ℝ)).measure_zero volume
  have hae_ne : ∀ᵐ x ∂unitIntervalMeasure, x ≠ (1 / 7 : ℝ) := by
    rw [ae_iff]
    have hset : {a : ℝ | ¬ a ≠ (1 / 7 : ℝ)} = {(1 / 7 : ℝ)} := by
      ext x
      simp
    rw [hset]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans hsingle.le) bot_le
  refine ⟨?_, ?_⟩
  · filter_upwards [example5Witness_ae, hae_ne] with x hx hne hlt
    rw [hx]
    simp only [example5WitnessFun]
    split_ifs with h1
    · left; rfl
    · right; rfl
  · filter_upwards [example5Witness_ae] with x hx hge
    rw [hx]
    simp only [example5WitnessFun]
    split_ifs with h1 h2 h3
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · left; rfl
    · right; rfl

/-- `example5Witness` is distinct from the center `example5Center`. -/
theorem example5Witness_ne_center : example5Witness ≠ example5Center := by
  intro heq
  have hmem := example5Witness_mem_circle
  rw [heq, CStarValuedMetricSpace.mem_circle_iff,
    (linftyOperatorMetric unitIntervalMeasure).dist_self] at hmem
  set u : Lp ℂ 2 unitIntervalMeasure := Lp.const 2 unitIntervalMeasure (1 : ℂ)
  have hu : example5Radius u = u := rfl
  rw [← hmem, zero_apply] at hu
  have hnorm : ‖u‖ = 0 := by
    rw [← hu, norm_zero]
  rw [Lp.norm_const' (2 : ℝ≥0∞) unitIntervalMeasure (1 : ℂ)
    (by norm_num) ENNReal.ofNat_ne_top] at hnorm
  have hvol : unitIntervalMeasure Set.univ = ENNReal.ofReal 1 := by
    simp [unitIntervalMeasure, unitIntervalSet, Real.volume_Icc]
  have hreal : unitIntervalMeasure.real Set.univ = 1 := by
    simp [Measure.real, hvol]
  rw [hreal] at hnorm
  norm_num at hnorm

end Example5

section Example10

/-- The off-circle element $g_0 = 1 \in L^\infty([0, 1])$ of Example 10 (representing the function
equal to $1$ on $(\mathbb{R} \setminus \mathbb{Q}) \cap [0, 1]$ and $\infty$ on the
Lebesgue-null set $\mathbb{Q} \cap [0, 1]$). -/
@[expose]
noncomputable def example10OffCircle : Lp ℝ ⊤ unitIntervalMeasure :=
  Lp.const ⊤ unitIntervalMeasure 1

/-- Unfolding of `example10OffCircle`. -/
theorem example10OffCircle_def :
    example10OffCircle = Lp.const ⊤ unitIntervalMeasure 1 := rfl

/-- Pointwise a.e. evaluation of `example10OffCircle`. -/
theorem example10OffCircle_ae :
    ∀ᵐ x ∂unitIntervalMeasure, example10OffCircle x = 1 :=
  Lp.coeFn_const (μ := unitIntervalMeasure) ⊤ (1 : ℝ)

/-- `example10OffCircle` does not lie on the circle $C_{f, \pi_h}^{C^*}$. -/
theorem example10OffCircle_not_mem_circle :
    example10OffCircle ∉ (linftyOperatorMetric unitIntervalMeasure).circle
      example5Center example5Radius := by
  rw [example5_mem_circle_iff]
  rintro ⟨_, hright⟩
  have hae_not : ∀ᵐ x ∂unitIntervalMeasure, ¬ (1 / 2 ≤ x) := by
    filter_upwards [example10OffCircle_ae, hright] with x h1 hr hge
    rcases hr hge with h2 | h0 <;> linarith
  have hzero : unitIntervalMeasure (Set.Ici (1 / 2 : ℝ)) = 0 := by
    rw [ae_iff] at hae_not
    convert hae_not using 2
    ext x
    simp
  have hsub : Set.Icc (1 / 2 : ℝ) 1 ⊆ Set.Ici (1 / 2 : ℝ) ∩ unitIntervalSet := by
    intro x hx
    exact ⟨hx.1, ⟨by linarith [hx.1], hx.2⟩⟩
  rw [unitIntervalMeasure, Measure.restrict_apply measurableSet_Ici] at hzero
  have hle : volume (Set.Icc (1 / 2 : ℝ) 1) ≤ 0 :=
    (measure_mono hsub).trans hzero.le
  rw [Real.volume_Icc] at hle
  norm_num at hle

/-- **Example 10**: the self-mapping $T : L^\infty([0, 1]) \to L^\infty([0, 1])$ fixing
$C_{f, \pi_h}^{C^*}$ pointwise and collapsing its complement onto $g_0$. -/
@[expose]
noncomputable def example10Map (g : Lp ℝ ⊤ unitIntervalMeasure) : Lp ℝ ⊤ unitIntervalMeasure :=
  @ite _ (g ∈ (linftyOperatorMetric unitIntervalMeasure).circle example5Center example5Radius)
    (Classical.propDecidable _) g example10OffCircle

/-- Function-level unfolding of `example10Map`. -/
theorem example10Map_def :
    example10Map = fun g ↦
      @ite _ (g ∈ (linftyOperatorMetric unitIntervalMeasure).circle example5Center example5Radius)
        (Classical.propDecidable _) g example10OffCircle := rfl

/-- Evaluation of `example10Map` on the circle $C_{f, \pi_h}^{C^*}$. -/
@[simp]
theorem example10Map_apply_of_mem {g : Lp ℝ ⊤ unitIntervalMeasure}
    (hg : g ∈ (linftyOperatorMetric unitIntervalMeasure).circle example5Center example5Radius) :
    example10Map g = g := by
  simp [example10Map, hg]

/-- Evaluation of `example10Map` outside the circle $C_{f, \pi_h}^{C^*}$. -/
@[simp]
theorem example10Map_apply_of_not_mem {g : Lp ℝ ⊤ unitIntervalMeasure}
    (hg : g ∉ (linftyOperatorMetric unitIntervalMeasure).circle example5Center example5Radius) :
    example10Map g = example10OffCircle := by
  simp [example10Map, hg]

/-- `example10Map` satisfies the Caristi-type radial descent condition `(2.2)` of Theorem 5 on
$C_{f, \pi_h}^{C^*}$. -/
theorem example10Map_satisfies_caristi_radial :
    ∀ g ∈ (linftyOperatorMetric unitIntervalMeasure).circle example5Center example5Radius,
      (linftyOperatorMetric unitIntervalMeasure).dist g (example10Map g) ≤
        radialPhi (linftyOperatorMetric unitIntervalMeasure) example5Center g -
          radialPhi (linftyOperatorMetric unitIntervalMeasure) example5Center (example10Map g) := by
  intro g hg
  simp [hg]

/-- `example10Map` satisfies the non-interior condition `(2.3)` of Theorem 5 on
$C_{f, \pi_h}^{C^*}$. -/
theorem example10Map_satisfies_non_interior :
    ∀ g ∈ (linftyOperatorMetric unitIntervalMeasure).circle example5Center example5Radius,
      example5Radius ≤
        (linftyOperatorMetric unitIntervalMeasure).dist (example10Map g) example5Center := by
  intro g hg
  rw [example10Map_apply_of_mem hg]
  exact le_of_eq ((CStarValuedMetricSpace.mem_circle_iff _).mp hg).symm

/-- **Example 10 (fixed circle)**: the circle $C_{f, \pi_h}^{C^*}$ is a fixed circle of
`example10Map` via Theorem 5 (`exists_fixedCircle_of_caristi_radial`). -/
theorem example10Map_isFixedCircle :
    IsFixedCircle (linftyOperatorMetric unitIntervalMeasure)
      example10Map example5Center example5Radius :=
  exists_fixedCircle_of_caristi_radial (linftyOperatorMetric unitIntervalMeasure)
    example10Map example5Center example5Radius
    example10Map_satisfies_caristi_radial example10Map_satisfies_non_interior

/-- `example10Map` is not the identity mapping on $L^\infty([0, 1])$. -/
theorem example10Map_ne_id : example10Map ≠ id := by
  intro hid
  have h0_not_mem :
      (0 : Lp ℝ ⊤ unitIntervalMeasure) ∉
        (linftyOperatorMetric unitIntervalMeasure).circle example5Center example5Radius := by
    intro h0
    rw [example5_mem_circle_iff] at h0
    have hae_not : ∀ᵐ x ∂unitIntervalMeasure, ¬ (x < 1 / 2) := by
      filter_upwards [Lp.coeFn_zero ℝ ⊤ unitIntervalMeasure, h0.1] with x hz hl hlt
      have hz0 : (0 : Lp ℝ ⊤ unitIntervalMeasure) x = 0 := hz
      rcases hl hlt with h1 | hm1
      · linarith
      · linarith
    have hzero : unitIntervalMeasure (Set.Iio (1 / 2 : ℝ)) = 0 := by
      rw [ae_iff] at hae_not
      convert hae_not using 2
      ext x
      simp
    have hsub : Set.Ico (0 : ℝ) (1 / 2) ⊆ Set.Iio (1 / 2 : ℝ) ∩ unitIntervalSet := by
      intro x hx
      exact ⟨hx.2, ⟨hx.1, by linarith [hx.2]⟩⟩
    rw [unitIntervalMeasure, Measure.restrict_apply measurableSet_Iio] at hzero
    have hle : volume (Set.Ico (0 : ℝ) (1 / 2)) ≤ 0 :=
      (measure_mono hsub).trans hzero.le
    rw [Real.volume_Ico] at hle
    norm_num at hle
  have happly : example10Map 0 = example10OffCircle :=
    example10Map_apply_of_not_mem h0_not_mem
  rw [hid, id_eq] at happly
  have h1_ae := example10OffCircle_ae
  rw [← happly] at h1_ae
  have hae_false : ∀ᵐ _ ∂unitIntervalMeasure, False := by
    filter_upwards [Lp.coeFn_zero ℝ ⊤ unitIntervalMeasure, h1_ae] with x hz h1
    have hz0 : (0 : Lp ℝ ⊤ unitIntervalMeasure) x = 0 := hz
    linarith
  have hzero : unitIntervalMeasure Set.univ = 0 := by
    rw [ae_iff] at hae_false
    convert hae_false using 2
    ext x
    simp
  rw [unitIntervalMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    unitIntervalSet, Real.volume_Icc] at hzero
  norm_num at hzero

end Example10

end Papers.arxiv_2104_03070
