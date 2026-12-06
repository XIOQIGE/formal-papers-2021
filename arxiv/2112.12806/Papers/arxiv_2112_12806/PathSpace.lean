module

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Papers.arxiv_2112_12806.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polish Path Space for the Delayed Cucker–Smale Mean-Field Limit

Complete, separable (Polish) metric model `RepPathSpace` for the Cucker–Smale
trajectory space over $(-\infty, T]$.

To obtain a Polish path space whose topology controls both positions and velocities on
$(-\infty, T]$ with continuous vanishing of velocities at $-\infty$, each path is represented via
the one-point compactification $u = (1 + \max(T - t, 0))^{-1} \in (0, 1]$ as a compatible pair
$(x, v) \in C([0, 1]; \mathbb{R}^d) \times C([0, 1]; \mathbb{R}^d)$ with $v(0) = 0$.

## Main declarations

* `timeToUnitVal`, `unitToTime`, `timeToUnit`:
  order-preserving homeomorphism $(-\infty, T] \cong (0, 1]$.
* `IsRepPath`, `RepPathSpace`: represented path space equipped
  with the $L^\infty + L^\infty$ metric, closed embedding into $C([0, 1]; \mathbb{R}^d)^2$,
  completeness, Polish topology, and Borel σ-algebra.
* `RepPathSpace.pos`, `RepPathSpace.vel`: physical-time path
  and velocity evaluations, regularity/FTC/Lipschitz estimates, asymptotic behavior as
  $t \to -\infty$, `InVelSpace` bridge, stationary paths `RepPathSpace.const`, non-constant witness
  `RepPathSpace.bumpWitness`, exact $L^\infty$ distance characterizations, and `ext_of_Iic`.

## Source correspondence (`arXiv:2112.12806`, compiled `main.tex`)

* Section 2: `\label{def:OmegasT}` (`IsRepPath`, `RepPathSpace`),
  `\label{def:norm}` (`RepPathSpace.instMetricSpace`).

## Formalization Notes

Under the literal definition `\eqref{def:OmegasT}` and norm `\eqref{def:norm}` in
`arXiv:2112.12806` (`main.tex` L452–465, L1352), the space $\Omega_{\mathfrak{s}}^T$ is neither
complete nor separable (see `Papers/arxiv_2112_12806/PathSpaceErrata.lean`), because the norm omits
$\lVert \dot\gamma \rVert_{L^\infty(-\infty, 0)}$ and $\gamma \in C^1_b$ has no asymptotic velocity
decay as $t \to -\infty$. `RepPathSpace` resolves both issues via the compactification on $[0, 1]$
with $v(0) = 0$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Topology

namespace Papers.arxiv_2112_12806

section TimeCompactification

/-- Real-valued time compactification `t ↦ (1 + max (T - t) 0)⁻¹`, mapping `(-∞, T]` onto
`(0, 1]` and `[T, ∞)` to `1`. -/
noncomputable def timeToUnitVal (T t : ℝ) : ℝ :=
  (1 + max (T - t) 0)⁻¹

/-- Inverse time coordinate `u ↦ T + 1 - u⁻¹` mapping `u ∈ (0, 1]` onto `(-∞, T]`. -/
noncomputable def unitToTime (T u : ℝ) : ℝ :=
  T + 1 - u⁻¹

lemma unitToTime_def (T u : ℝ) : unitToTime T u = T + 1 - u⁻¹ :=
  rfl

lemma timeToUnitVal_pos (T t : ℝ) : 0 < timeToUnitVal T t := by
  have h1 : (0 : ℝ) < 1 + max (T - t) 0 := by linarith [le_max_right (T - t) 0]
  exact inv_pos.mpr h1

lemma timeToUnitVal_le_one (T t : ℝ) : timeToUnitVal T t ≤ 1 := by
  have h1 : (1 : ℝ) ≤ 1 + max (T - t) 0 := le_add_of_nonneg_right (le_max_right _ _)
  exact inv_le_one_of_one_le₀ h1

/-- Compactified time coordinate `(-∞, T] → [0, 1]` defined by `(1 + max (T - t) 0)⁻¹`. -/
noncomputable def timeToUnit (T t : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨timeToUnitVal T t, (timeToUnitVal_pos T t).le, timeToUnitVal_le_one T t⟩

@[simp]
lemma timeToUnit_coe (T t : ℝ) : (timeToUnit T t : ℝ) = timeToUnitVal T t :=
  rfl

lemma timeToUnit_pos (T t : ℝ) : 0 < (timeToUnit T t : ℝ) :=
  timeToUnitVal_pos T t

lemma continuous_timeToUnitVal (T : ℝ) : Continuous (timeToUnitVal T) :=
  Continuous.inv₀ (continuous_const.add ((continuous_const.sub continuous_id).max continuous_const))
    fun t ↦ by linarith [le_max_right (T - t) 0]

lemma continuous_timeToUnit (T : ℝ) : Continuous (timeToUnit T) :=
  (continuous_timeToUnitVal T).subtype_mk _

lemma timeToUnitVal_of_le {T t : ℝ} (ht : t ≤ T) : timeToUnitVal T t = (1 + (T - t))⁻¹ := by
  rw [timeToUnitVal, max_eq_left (sub_nonneg.mpr ht)]

lemma timeToUnitVal_of_ge {T t : ℝ} (ht : T ≤ t) : timeToUnitVal T t = 1 := by
  rw [timeToUnitVal, max_eq_right (sub_nonpos.mpr ht), add_zero, inv_one]

@[simp]
lemma timeToUnit_self (T : ℝ) : timeToUnit T T = ⟨1, zero_le_one, le_rfl⟩ :=
  Subtype.ext (timeToUnitVal_of_ge le_rfl)

lemma unitToTime_timeToUnit {T t : ℝ} (ht : t ≤ T) :
    unitToTime T (timeToUnit T t : ℝ) = t := by
  rw [timeToUnit_coe, timeToUnitVal_of_le ht, unitToTime, inv_inv]
  ring

lemma unitToTime_le {T u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : unitToTime T u ≤ T := by
  have h1 : 1 ≤ u⁻¹ := (one_le_inv₀ hu0).mpr hu1
  rw [unitToTime]
  linarith

lemma timeToUnit_unitToTime {T u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    timeToUnit T (unitToTime T u) = ⟨u, hu0.le, hu1⟩ := by
  ext
  rw [timeToUnit_coe, timeToUnitVal_of_le (unitToTime_le hu0 hu1), unitToTime]
  have h : 1 + (T - (T + 1 - u⁻¹)) = u⁻¹ := by ring
  rw [h, inv_inv]

@[simp]
lemma unitToTime_one (T : ℝ) : unitToTime T 1 = T := by
  simp [unitToTime]

lemma timeToUnit_le_iff {T t₁ t₂ : ℝ} (ht₁ : t₁ ≤ T) :
    (timeToUnit T t₁ : ℝ) ≤ (timeToUnit T t₂ : ℝ) ↔ t₁ ≤ t₂ := by
  rw [timeToUnit_coe, timeToUnit_coe, timeToUnitVal_of_le ht₁]
  by_cases ht₂ : t₂ ≤ T
  · rw [timeToUnitVal_of_le ht₂, inv_le_inv₀ (by linarith) (by linarith)]
    constructor <;> intro h <;> linarith
  · have hlt : T < t₂ := lt_of_not_ge ht₂
    rw [timeToUnitVal_of_ge hlt.le]
    exact ⟨fun _ ↦ ht₁.trans hlt.le, fun _ ↦ inv_le_one_of_one_le₀ (by linarith)⟩

lemma timeToUnit_mono (T : ℝ) : Monotone (timeToUnit T) := by
  intro t₁ t₂ hle
  change (timeToUnit T t₁ : ℝ) ≤ (timeToUnit T t₂ : ℝ)
  by_cases ht₁ : t₁ ≤ T
  · exact (timeToUnit_le_iff ht₁).mpr hle
  · have hge : T ≤ t₁ := le_of_not_ge ht₁
    rw [timeToUnit_coe, timeToUnit_coe, timeToUnitVal_of_ge hge,
      timeToUnitVal_of_ge (hge.trans hle)]

lemma unitToTime_le_iff {T u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) :
    unitToTime T u₁ ≤ unitToTime T u₂ ↔ u₁ ≤ u₂ := by
  simp only [unitToTime]
  have h : u₂⁻¹ ≤ u₁⁻¹ ↔ u₁ ≤ u₂ := inv_le_inv₀ hu₂ hu₁
  constructor <;> intro hle
  · exact h.mp (by linarith)
  · linarith [h.mpr hle]

lemma continuousOn_unitToTime (T : ℝ) : ContinuousOn (unitToTime T) (Ioc 0 1) :=
  continuousOn_const.sub (continuousOn_inv₀.mono fun _ hu ↦ ne_of_gt hu.1)

lemma tendsto_timeToUnit_atBot (T : ℝ) :
    Tendsto (fun t ↦ (timeToUnit T t : ℝ)) atBot (𝓝 0) := by
  have hsub : Tendsto (fun t : ℝ ↦ T - t) atBot atTop := by
    rw [tendsto_atTop]
    intro b
    rw [eventually_atBot]
    exact ⟨T - b, fun t ht ↦ by linarith⟩
  have hlim : Tendsto (fun t : ℝ ↦ 1 + max (T - t) 0) atBot atTop :=
    tendsto_atTop_mono (fun t ↦ add_le_add_right (le_max_left (T - t) 0) 1)
      (tendsto_const_nhds.add_atTop hsub)
  simpa only [timeToUnit_coe, timeToUnitVal, Function.comp_def] using
    tendsto_inv_atTop_zero.comp hlim

end TimeCompactification

section RepPathSpace

/-- Continuous maps `[0, 1] → ℝ^d`, serving as the ambient function space for compactified paths
and velocities. -/
abbrev UnitPath (d : ℕ) : Type :=
  C(Set.Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d))

/-- Compatibility predicate defining represented paths `(x, v) ∈ C([0, 1]; ℝ^d) × C([0, 1]; ℝ^d)`
in `RepPathSpace s T d`: `v 0 = 0`, `‖v u‖ ≤ s`, `2s`-Lipschitz continuity of `v` in physical time
`unitToTime T u`, and the integral relation `x u₂ - x u₁ = ∫ t in unitToTime T u₁..unitToTime T u₂,
v (timeToUnit T t)` for all `u₁, u₂ ∈ (0, 1]`. -/
def IsRepPath (s T : ℝ) {d : ℕ} (p : UnitPath d × UnitPath d) : Prop :=
  p.2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 ∧
    (∀ u : Set.Icc (0 : ℝ) 1, ‖p.2 u‖ ≤ s) ∧
    (∀ u₁ : Set.Icc (0 : ℝ) 1, 0 < (u₁ : ℝ) → ∀ u₂ : Set.Icc (0 : ℝ) 1, 0 < (u₂ : ℝ) →
      ‖p.2 u₁ - p.2 u₂‖ ≤ 2 * s * |unitToTime T u₁ - unitToTime T u₂|) ∧
    (∀ u₁ : Set.Icc (0 : ℝ) 1, 0 < (u₁ : ℝ) → ∀ u₂ : Set.Icc (0 : ℝ) 1, 0 < (u₂ : ℝ) →
      p.1 u₂ - p.1 u₁ =
        ∫ t in unitToTime T (u₁ : ℝ)..unitToTime T (u₂ : ℝ), p.2 (timeToUnit T t))

lemma isRepPath_def (s T : ℝ) {d : ℕ} (p : UnitPath d × UnitPath d) :
    IsRepPath s T p =
      (p.2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 ∧
        (∀ u : Set.Icc (0 : ℝ) 1, ‖p.2 u‖ ≤ s) ∧
        (∀ u₁ : Set.Icc (0 : ℝ) 1, 0 < (u₁ : ℝ) → ∀ u₂ : Set.Icc (0 : ℝ) 1, 0 < (u₂ : ℝ) →
          ‖p.2 u₁ - p.2 u₂‖ ≤ 2 * s * |unitToTime T u₁ - unitToTime T u₂|) ∧
        (∀ u₁ : Set.Icc (0 : ℝ) 1, 0 < (u₁ : ℝ) → ∀ u₂ : Set.Icc (0 : ℝ) 1, 0 < (u₂ : ℝ) →
          p.1 u₂ - p.1 u₁ =
            ∫ t in unitToTime T (u₁ : ℝ)..unitToTime T (u₂ : ℝ), p.2 (timeToUnit T t))) :=
  rfl

@[simp, grind =]
lemma isRepPath_iff (s T : ℝ) {d : ℕ} (p : UnitPath d × UnitPath d) :
    IsRepPath s T p ↔
      p.2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 ∧
        (∀ u : Set.Icc (0 : ℝ) 1, ‖p.2 u‖ ≤ s) ∧
        (∀ u₁ : Set.Icc (0 : ℝ) 1, 0 < (u₁ : ℝ) → ∀ u₂ : Set.Icc (0 : ℝ) 1, 0 < (u₂ : ℝ) →
          ‖p.2 u₁ - p.2 u₂‖ ≤ 2 * s * |unitToTime T u₁ - unitToTime T u₂|) ∧
        (∀ u₁ : Set.Icc (0 : ℝ) 1, 0 < (u₁ : ℝ) → ∀ u₂ : Set.Icc (0 : ℝ) 1, 0 < (u₂ : ℝ) →
          p.1 u₂ - p.1 u₁ =
            ∫ t in unitToTime T (u₁ : ℝ)..unitToTime T (u₂ : ℝ), p.2 (timeToUnit T t)) :=
  Iff.rfl

/-- Represented path space over `(-∞, T]`, defined as the subtype of pairs
`(posMap, velMap) ∈ C([0, 1]; ℝ^d) × C([0, 1]; ℝ^d)` satisfying `IsRepPath s T`. -/
def RepPathSpace (s T : ℝ) (d : ℕ) : Type :=
  { p : UnitPath d × UnitPath d // IsRepPath s T p }

namespace RepPathSpace

/-- Compactified position component `x ∈ C([0, 1]; ℝ^d)` of a represented path. -/
def posMap {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) : UnitPath d :=
  γ.1.1

/-- Compactified velocity component `v ∈ C([0, 1]; ℝ^d)` of a represented path. -/
def velMap {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) : UnitPath d :=
  γ.1.2

/-- Construct an element of `RepPathSpace s T d` from position and velocity maps on `[0, 1]`
satisfying `IsRepPath s T`. -/
def mk {s T : ℝ} {d : ℕ} (posMap velMap : UnitPath d)
    (h : IsRepPath s T (posMap, velMap)) : RepPathSpace s T d :=
  ⟨(posMap, velMap), h⟩

@[simp]
lemma posMap_mk {s T : ℝ} {d : ℕ} (posMap velMap : UnitPath d)
    (h : IsRepPath s T (posMap, velMap)) : (mk posMap velMap h).posMap = posMap :=
  rfl

@[simp]
lemma velMap_mk {s T : ℝ} {d : ℕ} (posMap velMap : UnitPath d)
    (h : IsRepPath s T (posMap, velMap)) : (mk posMap velMap h).velMap = velMap :=
  rfl

/-- Two represented paths are equal when their position and velocity maps on `[0, 1]` agree. -/
@[ext]
lemma ext {s T : ℝ} {d : ℕ} {γ ξ : RepPathSpace s T d}
    (hpos : γ.posMap = ξ.posMap) (hvel : γ.velMap = ξ.velMap) : γ = ξ :=
  Subtype.ext (Prod.ext hpos hvel)

lemma isRepPath {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) :
    IsRepPath s T (γ.posMap, γ.velMap) :=
  γ.2

/-- Metric on `RepPathSpace s T d`: sum of uniform `L^∞([0, 1])` distances of positions and
velocities. -/
noncomputable instance instMetricSpace (s T : ℝ) (d : ℕ) : MetricSpace (RepPathSpace s T d) where
  dist γ ξ := dist γ.posMap ξ.posMap + dist γ.velMap ξ.velMap
  dist_self γ := by simp
  dist_comm γ ξ := by simp only [dist_comm]
  dist_triangle γ ξ η := by
    calc
      dist γ.posMap η.posMap + dist γ.velMap η.velMap
          ≤ (dist γ.posMap ξ.posMap + dist ξ.posMap η.posMap) +
              (dist γ.velMap ξ.velMap + dist ξ.velMap η.velMap) :=
            add_le_add (dist_triangle _ _ _) (dist_triangle _ _ _)
      _ = (dist γ.posMap ξ.posMap + dist γ.velMap ξ.velMap) +
            (dist ξ.posMap η.posMap + dist ξ.velMap η.velMap) := by ring
  edist γ ξ := edist γ.posMap ξ.posMap + edist γ.velMap ξ.velMap
  edist_dist γ ξ := by
    simp only [edist_dist, ENNReal.ofReal_add dist_nonneg dist_nonneg]
  eq_of_dist_eq_zero {γ ξ} h := by
    have hpos : dist γ.posMap ξ.posMap = 0 :=
      le_antisymm (by linarith [dist_nonneg (x := γ.velMap) (y := ξ.velMap)]) dist_nonneg
    have hvel : dist γ.velMap ξ.velMap = 0 :=
      le_antisymm (by linarith [dist_nonneg (x := γ.posMap) (y := ξ.posMap)]) dist_nonneg
    exact RepPathSpace.ext (eq_of_dist_eq_zero hpos) (eq_of_dist_eq_zero hvel)

@[simp]
lemma dist_eq {s T : ℝ} {d : ℕ} (γ ξ : RepPathSpace s T d) :
    dist γ ξ = dist γ.posMap ξ.posMap + dist γ.velMap ξ.velMap :=
  rfl

@[simp]
lemma edist_eq {s T : ℝ} {d : ℕ} (γ ξ : RepPathSpace s T d) :
    edist γ ξ = edist γ.posMap ξ.posMap + edist γ.velMap ξ.velMap :=
  rfl

private lemma continuous_intervalIntegral_timeToUnit (T a b : ℝ) (d : ℕ) :
    Continuous (fun q : UnitPath d ↦ ∫ t in a..b, q (timeToUnit T t)) := by
  refine (LipschitzWith.of_dist_le_mul (K := (|b - a|).toNNReal) fun q₁ q₂ ↦ ?_).continuous
  rw [dist_eq_norm, Real.coe_toNNReal _ (abs_nonneg _)]
  have h1 : IntervalIntegrable (fun t ↦ q₁ (timeToUnit T t)) volume a b :=
    (q₁.continuous.comp (continuous_timeToUnit T)).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun t ↦ q₂ (timeToUnit T t)) volume a b :=
    (q₂.continuous.comp (continuous_timeToUnit T)).intervalIntegrable a b
  rw [← intervalIntegral.integral_sub h1 h2]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := dist q₁ q₂) fun t _ ↦ ?_).trans
    (by rw [mul_comm])
  simpa only [dist_eq_norm] using
    ContinuousMap.dist_apply_le_dist (f := q₁) (g := q₂) (timeToUnit T t)

/-- The compatibility predicate `IsRepPath s T` cuts out a closed subset of
`UnitPath d × UnitPath d`. -/
lemma isClosed_isRepPath (s T : ℝ) (d : ℕ) :
    IsClosed { p : UnitPath d × UnitPath d | IsRepPath s T p } := by
  have hc1 : IsClosed { p : UnitPath d × UnitPath d |
      p.2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 } :=
    isClosed_singleton.preimage ((continuous_eval_const _).comp continuous_snd)
  have hc2 : IsClosed { p : UnitPath d × UnitPath d | ∀ u : Set.Icc (0 : ℝ) 1, ‖p.2 u‖ ≤ s } := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun u ↦ isClosed_le
      ((continuous_eval_const u).comp continuous_snd).norm continuous_const
  have hc3 : IsClosed { p : UnitPath d × UnitPath d |
      ∀ u₁ : Set.Icc (0 : ℝ) 1, 0 < (u₁ : ℝ) → ∀ u₂ : Set.Icc (0 : ℝ) 1, 0 < (u₂ : ℝ) →
        ‖p.2 u₁ - p.2 u₂‖ ≤ 2 * s * |unitToTime T u₁ - unitToTime T u₂| } := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun u₁ ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun u₂ ↦ isClosed_iInter fun _ ↦ isClosed_le ?_ continuous_const
    exact (((continuous_eval_const u₁).comp continuous_snd).sub
      ((continuous_eval_const u₂).comp continuous_snd)).norm
  have hc4 : IsClosed { p : UnitPath d × UnitPath d |
      ∀ u₁ : Set.Icc (0 : ℝ) 1, 0 < (u₁ : ℝ) → ∀ u₂ : Set.Icc (0 : ℝ) 1, 0 < (u₂ : ℝ) →
        p.1 u₂ - p.1 u₁ =
          ∫ t in unitToTime T (u₁ : ℝ)..unitToTime T (u₂ : ℝ), p.2 (timeToUnit T t) } := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun u₁ ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun u₂ ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_eq (((continuous_eval_const u₂).comp continuous_fst).sub
      ((continuous_eval_const u₁).comp continuous_fst))
      ((continuous_intervalIntegral_timeToUnit T (unitToTime T u₁) (unitToTime T u₂) d).comp
        continuous_snd)
  exact hc1.inter (hc2.inter (hc3.inter hc4))

private lemma isUniformInducing_val (s T : ℝ) (d : ℕ) :
    IsUniformInducing (fun γ : RepPathSpace s T d ↦ (γ.posMap, γ.velMap)) := by
  let f : RepPathSpace s T d → UnitPath d × UnitPath d := fun γ ↦ (γ.posMap, γ.velMap)
  have hf_lip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun γ ξ ↦ by
    rw [NNReal.coe_one, one_mul, Prod.dist_eq, dist_eq]
    exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)
  refine ⟨le_antisymm ?_ hf_lip.uniformContinuous.le_comap⟩
  intro S hS
  obtain ⟨ε, hε, hSε⟩ := Metric.mem_uniformity_dist.mp hS
  refine Filter.mem_comap.mpr ⟨{ p | dist p.1 p.2 < ε / 2 },
    Metric.dist_mem_uniformity (half_pos hε), ?_⟩
  rintro ⟨γ, ξ⟩ hlt
  apply hSε
  have hbound : dist γ ξ ≤ 2 * dist (f γ) (f ξ) := by
    rw [dist_eq, Prod.dist_eq]
    linarith [le_max_left (dist γ.posMap ξ.posMap) (dist γ.velMap ξ.velMap),
      le_max_right (dist γ.posMap ξ.posMap) (dist γ.velMap ξ.velMap)]
  exact hbound.trans_lt (by linarith [show dist (f γ) (f ξ) < ε / 2 from hlt])

private lemma range_val (s T : ℝ) (d : ℕ) :
    Set.range (fun γ : RepPathSpace s T d ↦ (γ.posMap, γ.velMap)) =
      { p : UnitPath d × UnitPath d | IsRepPath s T p } := by
  ext p
  exact ⟨fun ⟨γ, h⟩ ↦ h ▸ γ.isRepPath, fun hp ↦ ⟨⟨p, hp⟩, rfl⟩⟩

private lemma completeSpace_unitPath (d : ℕ) : CompleteSpace (UnitPath d) :=
  (ContinuousMap.isometryEquivBoundedOfCompact _ _).completeSpace_iff.mpr inferInstance

/-- The canonical embedding `(posMap, velMap) : RepPathSpace s T d → UnitPath d × UnitPath d` is a
closed topological embedding. -/
lemma isClosedEmbedding_val (s T : ℝ) (d : ℕ) :
    IsClosedEmbedding (fun γ : RepPathSpace s T d ↦ (γ.posMap, γ.velMap)) := by
  have hinj : Function.Injective (fun γ : RepPathSpace s T d ↦ (γ.posMap, γ.velMap)) :=
    fun γ ξ h ↦ ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine ⟨⟨(isUniformInducing_val s T d).isInducing, hinj⟩, ?_⟩
  rw [range_val]
  exact isClosed_isRepPath s T d

/-- `RepPathSpace s T d` is a complete metric space. -/
instance instCompleteSpace (s T : ℝ) (d : ℕ) : CompleteSpace (RepPathSpace s T d) := by
  have : CompleteSpace (UnitPath d) := completeSpace_unitPath d
  rw [completeSpace_iff_isComplete_range (isUniformInducing_val s T d), range_val]
  exact (isClosed_isRepPath s T d).isComplete

/-- `RepPathSpace s T d` is a Polish topological space. -/
instance instPolishSpace (s T : ℝ) (d : ℕ) : PolishSpace (RepPathSpace s T d) := by
  have : CompleteSpace (UnitPath d) := completeSpace_unitPath d
  exact (isClosedEmbedding_val s T d).polishSpace

/-- Borel measurable space structure on `RepPathSpace s T d`. -/
noncomputable instance instMeasurableSpace (s T : ℝ) (d : ℕ) :
    MeasurableSpace (RepPathSpace s T d) :=
  borel (RepPathSpace s T d)

/-- `RepPathSpace s T d` carries the Borel σ-algebra of its metric topology. -/
instance instBorelSpace (s T : ℝ) (d : ℕ) : BorelSpace (RepPathSpace s T d) :=
  ⟨rfl⟩

end RepPathSpace

end RepPathSpace

section PathEvaluations

namespace RepPathSpace

/-- Physical-time position `γ(t) := γ.posMap (timeToUnit T t)`. -/
noncomputable def pos {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  γ.posMap (timeToUnit T t)

lemma pos_def {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) (t : ℝ) :
    γ.pos t = γ.posMap (timeToUnit T t) :=
  rfl

/-- Physical-time velocity `v(t) := γ.velMap (timeToUnit T t)`. -/
noncomputable def vel {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  γ.velMap (timeToUnit T t)

lemma vel_def {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) (t : ℝ) :
    γ.vel t = γ.velMap (timeToUnit T t) :=
  rfl

lemma continuous_pos {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) : Continuous γ.pos :=
  γ.posMap.continuous.comp (continuous_timeToUnit T)

lemma continuous_vel {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) : Continuous γ.vel :=
  γ.velMap.continuous.comp (continuous_timeToUnit T)

lemma continuousOn_pos {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) :
    ContinuousOn γ.pos (Iic T) :=
  γ.continuous_pos.continuousOn

lemma continuousOn_vel {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) :
    ContinuousOn γ.vel (Iic T) :=
  γ.continuous_vel.continuousOn

lemma norm_vel_le {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) (t : ℝ) : ‖γ.vel t‖ ≤ s :=
  γ.isRepPath.2.1 (timeToUnit T t)

lemma nonneg_speed {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) : 0 ≤ s :=
  (norm_nonneg _).trans (γ.norm_vel_le T)

lemma norm_vel_sub_le {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ≤ T) (ht₂ : t₂ ≤ T) :
    ‖γ.vel t₁ - γ.vel t₂‖ ≤ 2 * s * |t₁ - t₂| := by
  have h := γ.isRepPath.2.2.1 (timeToUnit T t₁) (timeToUnit_pos T t₁)
    (timeToUnit T t₂) (timeToUnit_pos T t₂)
  rwa [unitToTime_timeToUnit ht₁, unitToTime_timeToUnit ht₂] at h

lemma pos_sub_eq_integral {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ≤ T) (ht₂ : t₂ ≤ T) :
    γ.pos t₂ - γ.pos t₁ = ∫ t in t₁..t₂, γ.vel t := by
  have h := γ.isRepPath.2.2.2 (timeToUnit T t₁) (timeToUnit_pos T t₁)
    (timeToUnit T t₂) (timeToUnit_pos T t₂)
  rwa [unitToTime_timeToUnit ht₁, unitToTime_timeToUnit ht₂] at h

lemma norm_pos_sub_le {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ≤ T) (ht₂ : t₂ ≤ T) :
    ‖γ.pos t₁ - γ.pos t₂‖ ≤ s * |t₁ - t₂| := by
  rw [pos_sub_eq_integral γ ht₂ ht₁]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ γ.norm_vel_le t

lemma hasDerivWithinAt_pos {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) {t : ℝ} (ht : t ≤ T) :
    HasDerivWithinAt γ.pos (γ.vel t) (Iic T) t := by
  have hcongr : EqOn γ.pos (fun y ↦ γ.pos T + ∫ u in T..y, γ.vel u) (Iic T) := fun y hy ↦ by
    have hsub := pos_sub_eq_integral γ (le_rfl : T ≤ T) hy
    dsimp only
    rw [← hsub]
    abel
  refine HasDerivWithinAt.congr_of_eventuallyEq ?_ (hcongr.eventuallyEq_of_mem self_mem_nhdsWithin)
    (hcongr ht)
  have hint : IntervalIntegrable γ.vel volume T t :=
    γ.continuous_vel.intervalIntegrable T t
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hmeas : StronglyMeasurableAtFilter γ.vel (𝓝[≤] t) :=
      γ.continuous_vel.stronglyMeasurableAtFilter volume (𝓝[≤] t)
    exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Iic t) (t := Iic t) hint hmeas
      γ.continuous_vel.continuousWithinAt).const_add (γ.pos t)
  · have hmeas : StronglyMeasurableAtFilter γ.vel (𝓝 t) :=
      γ.continuous_vel.stronglyMeasurableAtFilter volume (𝓝 t)
    have hder := intervalIntegral.integral_hasDerivAt_right hint hmeas γ.continuous_vel.continuousAt
    exact (hder.const_add (γ.pos T)).hasDerivWithinAt

lemma hasDerivWithinAt_pos_Icc {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) {t : ℝ}
    (ht : t ∈ Icc 0 T) : HasDerivWithinAt γ.pos (γ.vel t) (Icc 0 T) t :=
  (γ.hasDerivWithinAt_pos ht.2).mono Icc_subset_Iic_self

/-- As `t → -∞`, `γ.pos t` converges to the compactified endpoint `γ.posMap 0`. -/
lemma tendsto_pos_atBot {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) :
    Tendsto γ.pos atBot (𝓝 (γ.posMap ⟨0, left_mem_Icc.mpr zero_le_one⟩)) :=
  (γ.posMap.continuous.continuousAt.tendsto).comp
    (tendsto_subtype_rng.mpr (tendsto_timeToUnit_atBot T))

/-- As `t → -∞`, the velocity `γ.vel t` decays to `0`. -/
lemma tendsto_vel_atBot {s T : ℝ} {d : ℕ} (γ : RepPathSpace s T d) :
    Tendsto γ.vel atBot (𝓝 0) := by
  have hlim : Tendsto (fun t ↦ timeToUnit T t) atBot (𝓝 ⟨0, left_mem_Icc.mpr zero_le_one⟩) :=
    tendsto_subtype_rng.mpr (tendsto_timeToUnit_atBot T)
  have h := (γ.velMap.continuous.continuousAt.tendsto).comp hlim
  rwa [γ.isRepPath.1] at h

/-- Any finite family of represented paths yields a velocity profile in `InVelSpace s T`. -/
lemma vel_mem_inVelSpace {s T : ℝ} {d N : ℕ} (γ : Fin N → RepPathSpace s T d) :
    InVelSpace s T (fun i ↦ (γ i).vel) :=
  (inVelSpace_iff s T _).mpr ⟨fun i ↦ (γ i).continuousOn_vel, fun i t _ ↦ (γ i).norm_vel_le t⟩

lemma lipschitzWith_pos_apply {s T : ℝ} {d : ℕ} (t : ℝ) :
    LipschitzWith 1 (fun γ : RepPathSpace s T d ↦ γ.pos t) :=
  LipschitzWith.of_dist_le_mul fun γ ξ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq]
    exact (ContinuousMap.dist_apply_le_dist (timeToUnit T t)).trans
      (le_add_of_nonneg_right dist_nonneg)

lemma lipschitzWith_vel_apply {s T : ℝ} {d : ℕ} (t : ℝ) :
    LipschitzWith 1 (fun γ : RepPathSpace s T d ↦ γ.vel t) :=
  LipschitzWith.of_dist_le_mul fun γ ξ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq]
    exact (ContinuousMap.dist_apply_le_dist (timeToUnit T t)).trans
      (le_add_of_nonneg_left dist_nonneg)

lemma continuous_pos_apply {s T : ℝ} {d : ℕ} (t : ℝ) :
    Continuous (fun γ : RepPathSpace s T d ↦ γ.pos t) :=
  (lipschitzWith_pos_apply t).continuous

lemma continuous_vel_apply {s T : ℝ} {d : ℕ} (t : ℝ) :
    Continuous (fun γ : RepPathSpace s T d ↦ γ.vel t) :=
  (lipschitzWith_vel_apply t).continuous

/-- Stationary path with constant position `x₀` and identically zero velocity. -/
def const {s T : ℝ} {d : ℕ} (hs : 0 ≤ s) (x₀ : EuclideanSpace ℝ (Fin d)) :
    RepPathSpace s T d :=
  mk (ContinuousMap.const _ x₀) 0 <| by
    refine ⟨rfl, fun _ ↦ by simpa using hs, fun _ _ _ _ ↦ ?_, fun _ _ _ _ ↦ by simp⟩
    simpa only [ContinuousMap.zero_apply, sub_self, norm_zero] using
      mul_nonneg (mul_nonneg zero_le_two hs) (abs_nonneg _)

@[simp]
lemma const_pos {s T : ℝ} {d : ℕ} (hs : 0 ≤ s) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (const (T := T) hs x₀).pos t = x₀ :=
  rfl

@[simp]
lemma const_vel {s T : ℝ} {d : ℕ} (hs : 0 ≤ s) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (const (T := T) hs x₀).vel t = 0 :=
  rfl

/-- `RepPathSpace s T d` is nonempty whenever the speed bound `s ≥ 0`. -/
lemma nonempty_of_nonneg {s T : ℝ} {d : ℕ} (hs : 0 ≤ s) : Nonempty (RepPathSpace s T d) :=
  ⟨const hs 0⟩

/-- Explicit non-constant represented path witness in `RepPathSpace s T d` for `s > 0` and
`d > 0`, given in physical time by `pos t = s * (1 + T - t)⁻¹ • e₀` and
`vel t = s * (1 + T - t)⁻² • e₀` for `t ≤ T`. -/
noncomputable def bumpWitness {s T : ℝ} {d : ℕ} (hs : 0 < s) (hd : 0 < d) :
    RepPathSpace s T d :=
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let xM : UnitPath d := ⟨fun u ↦ (s * (u : ℝ)) • e₀, by fun_prop⟩
  let vM : UnitPath d := ⟨fun u ↦ (s * (u : ℝ) ^ 2) • e₀, by fun_prop⟩
  mk xM vM <| by
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    refine ⟨by simp [vM], fun u ↦ ?_, fun u₁ hu₁ u₂ hu₂ ↦ ?_, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    · rw [ContinuousMap.coe_mk, norm_smul, he₀, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hs.le (sq_nonneg _))]
      have hu2 : (u : ℝ) ^ 2 ≤ 1 := by nlinarith [u.2.1, u.2.2]
      exact mul_le_of_le_one_right hs.le hu2
    · have hlip_u : |(u₁ : ℝ) - (u₂ : ℝ)| ≤ |unitToTime T u₁ - unitToTime T u₂| := by
        rw [unitToTime, unitToTime,
          show T + 1 - (u₁ : ℝ)⁻¹ - (T + 1 - (u₂ : ℝ)⁻¹) =
            ((u₁ : ℝ) - (u₂ : ℝ)) / ((u₁ : ℝ) * (u₂ : ℝ)) by
              field_simp [hu₁.ne', hu₂.ne']; ring,
          abs_div, abs_of_pos (mul_pos hu₁ hu₂)]
        exact (le_div_iff₀ (mul_pos hu₁ hu₂)).mpr
          (mul_le_of_le_one_right (abs_nonneg _)
            ((mul_le_of_le_one_left hu₂.le u₁.2.2).trans u₂.2.2))
      have hsq : |(u₁ : ℝ) ^ 2 - (u₂ : ℝ) ^ 2| ≤ 2 * |(u₁ : ℝ) - (u₂ : ℝ)| := by
        rw [show (u₁ : ℝ) ^ 2 - (u₂ : ℝ) ^ 2 = ((u₁ : ℝ) + u₂) * (u₁ - u₂) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by rw [abs_of_nonneg (add_nonneg hu₁.le hu₂.le)]; linarith [u₁.2.2, u₂.2.2])
          (abs_nonneg _)
      dsimp only [vM, ContinuousMap.coe_mk]
      rw [← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs,
        show s * (u₁ : ℝ) ^ 2 - s * (u₂ : ℝ) ^ 2 = s * ((u₁ : ℝ) ^ 2 - (u₂ : ℝ) ^ 2) by ring,
        abs_mul, abs_of_pos hs]
      calc
        s * |(u₁ : ℝ) ^ 2 - (u₂ : ℝ) ^ 2| ≤ s * (2 * |(u₁ : ℝ) - (u₂ : ℝ)|) :=
            mul_le_mul_of_nonneg_left hsq hs.le
        _ ≤ s * (2 * |unitToTime T u₁ - unitToTime T u₂|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlip_u zero_le_two) hs.le
        _ = 2 * s * |unitToTime T u₁ - unitToTime T u₂| := by ring
    · let f : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (s * (1 + (T - t))⁻¹) • e₀
      have hsub : uIcc (unitToTime T (u₁ : ℝ)) (unitToTime T (u₂ : ℝ)) ⊆ Iic T := fun t ht ↦ by
        rcases mem_uIcc.mp ht with ⟨_, h⟩ | ⟨_, h⟩
        · exact h.trans (unitToTime_le hu₂ u₂.2.2)
        · exact h.trans (unitToTime_le hu₁ u₁.2.2)
      have hder : ∀ t ∈ uIcc (unitToTime T (u₁ : ℝ)) (unitToTime T (u₂ : ℝ)),
          HasDerivAt f (vM (timeToUnit T t)) t := fun t ht ↦ by
        have htT : t ≤ T := hsub ht
        have hpos : 0 < 1 + (T - t) := by linarith
        have hd_aff : HasDerivAt (fun x ↦ 1 + (T - x)) (-1) t := by
          simpa using ((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_add 1
        have hd_sc : HasDerivAt (fun x ↦ s * (1 + (T - x))⁻¹)
            (s * ((1 + (T - t))⁻¹ ^ 2)) t := by
          have hd := ((hasDerivAt_inv hpos.ne').comp t hd_aff).const_mul s
          exact hd.congr_deriv (by rw [inv_pow]; ring)
        simpa [f, vM, timeToUnit_coe, timeToUnitVal_of_le htT] using hd_sc.smul_const e₀
      have hint : IntervalIntegrable (fun t ↦ vM (timeToUnit T t)) volume
          (unitToTime T u₁) (unitToTime T u₂) :=
        ((ContinuousMap.continuous vM).comp (continuous_timeToUnit T)).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
      have hu_eq (u : Set.Icc (0 : ℝ) 1) (hu : 0 < (u : ℝ)) :
          (1 + (T - unitToTime T u))⁻¹ = (u : ℝ) := by
        rw [unitToTime]
        have h : 1 + (T - (T + 1 - (u : ℝ)⁻¹)) = (u : ℝ)⁻¹ := by ring
        rw [h, inv_inv]
      dsimp only [xM, ContinuousMap.coe_mk, f]
      rw [hu_eq u₁ hu₁, hu_eq u₂ hu₂]

lemma bumpWitness_nonconst {s T : ℝ} {d : ℕ} (hs : 0 < s) (hd : 0 < d) :
    (bumpWitness (T := T) hs hd).pos T ≠ (bumpWitness (T := T) hs hd).pos (T - 1) := by
  intro h
  have h0 : (bumpWitness (T := T) hs hd).pos T ⟨0, hd⟩ = s := by
    simp [bumpWitness, pos]
  have h1 : (bumpWitness (T := T) hs hd).pos (T - 1) ⟨0, hd⟩ = s / 2 := by
    simp [bumpWitness, pos, timeToUnitVal_of_le (by linarith : T - 1 ≤ T)]
    ring
  have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩) h
  rw [h0, h1] at hcoord
  linarith

lemma norm_pos_sub_le_dist {s T : ℝ} {d : ℕ} (γ ξ : RepPathSpace s T d) (t : ℝ) :
    ‖γ.pos t - ξ.pos t‖ ≤ dist γ.posMap ξ.posMap := by
  simpa only [pos, dist_eq_norm] using
    ContinuousMap.dist_apply_le_dist (f := γ.posMap) (g := ξ.posMap) (timeToUnit T t)

lemma norm_vel_sub_le_dist {s T : ℝ} {d : ℕ} (γ ξ : RepPathSpace s T d) (t : ℝ) :
    ‖γ.vel t - ξ.vel t‖ ≤ dist γ.velMap ξ.velMap := by
  simpa only [vel, dist_eq_norm] using
    ContinuousMap.dist_apply_le_dist (f := γ.velMap) (g := ξ.velMap) (timeToUnit T t)

private lemma continuousMap_dist_le_iff_Iic {d : ℕ} (T : ℝ) {f g : UnitPath d} {M : ℝ}
    (hM : 0 ≤ M) :
    dist f g ≤ M ↔ ∀ t ≤ T, ‖f (timeToUnit T t) - g (timeToUnit T t)‖ ≤ M := by
  constructor
  · intro h t _
    exact le_trans (by simpa only [dist_eq_norm] using
      ContinuousMap.dist_apply_le_dist (f := f) (g := g) (timeToUnit T t)) h
  · intro h
    rw [ContinuousMap.dist_le hM]
    intro u
    rw [dist_eq_norm]
    rcases eq_or_lt_of_le u.2.1 with hu0 | hpos
    · have hu_eq : u = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext hu0.symm
      rw [hu_eq]
      let seq : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
        ⟨((n : ℝ) + 1)⁻¹, (inv_pos.mpr (by positivity)).le, inv_le_one_of_one_le₀ (by linarith)⟩
      have hseq_lim : Tendsto seq atTop (𝓝 ⟨0, left_mem_Icc.mpr zero_le_one⟩) := by
        rw [tendsto_subtype_rng]
        simpa [seq, Function.comp_def] using tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcont : Continuous (fun w : Set.Icc (0 : ℝ) 1 ↦ ‖f w - g w‖) :=
        (f.continuous.sub g.continuous).norm
      refine le_of_tendsto (hcont.continuousAt.tendsto.comp hseq_lim)
        (Eventually.of_forall fun n ↦ ?_)
      have hn : 0 < (seq n : ℝ) := inv_pos.mpr (by positivity)
      have hmem := h (unitToTime T (seq n)) (unitToTime_le hn (seq n).2.2)
      rwa [timeToUnit_unitToTime hn (seq n).2.2] at hmem
    · have hmem := h (unitToTime T u) (unitToTime_le hpos u.2.2)
      rwa [timeToUnit_unitToTime hpos u.2.2] at hmem

lemma dist_posMap_le_iff {s T : ℝ} {d : ℕ} {γ ξ : RepPathSpace s T d} {M : ℝ} (hM : 0 ≤ M) :
    dist γ.posMap ξ.posMap ≤ M ↔ ∀ t ≤ T, ‖γ.pos t - ξ.pos t‖ ≤ M :=
  continuousMap_dist_le_iff_Iic T hM

lemma dist_velMap_le_iff {s T : ℝ} {d : ℕ} {γ ξ : RepPathSpace s T d} {M : ℝ} (hM : 0 ≤ M) :
    dist γ.velMap ξ.velMap ≤ M ↔ ∀ t ≤ T, ‖γ.vel t - ξ.vel t‖ ≤ M :=
  continuousMap_dist_le_iff_Iic T hM

lemma dist_le_add_of_bounds {s T : ℝ} {d : ℕ} {γ ξ : RepPathSpace s T d} {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hpos : ∀ t ≤ T, ‖γ.pos t - ξ.pos t‖ ≤ M₁)
    (hvel : ∀ t ≤ T, ‖γ.vel t - ξ.vel t‖ ≤ M₂) :
    dist γ ξ ≤ M₁ + M₂ := by
  rw [dist_eq]
  exact add_le_add ((dist_posMap_le_iff hM₁).mpr hpos) ((dist_velMap_le_iff hM₂).mpr hvel)

/-- Two represented paths are equal when their physical-time positions and velocities agree
everywhere on `(-∞, T]`. -/
lemma ext_of_Iic {s T : ℝ} {d : ℕ} {γ ξ : RepPathSpace s T d}
    (hpos : ∀ t ≤ T, γ.pos t = ξ.pos t) (hvel : ∀ t ≤ T, γ.vel t = ξ.vel t) : γ = ξ := by
  refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
  simpa only [add_zero] using dist_le_add_of_bounds le_rfl le_rfl
    (fun t ht ↦ by simp [hpos t ht]) (fun t ht ↦ by simp [hvel t ht])

end RepPathSpace

end PathEvaluations

end Papers.arxiv_2112_12806
