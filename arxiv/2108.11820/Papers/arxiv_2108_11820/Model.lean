module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. K. Boahen, T. Katsekpor, K.
   Doku-Amponsah, "Large deviations for spatial telecommunication systems: The boolean
   model", arXiv:2108.11820v1, https://arxiv.org/abs/2108.11820. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Spatial Boolean Telecommunication Network Model, Kernels, and Rate Functions

This module formalizes Section 2 and the measure-valued model infrastructure for Sections 3–5 of
A. K. Boahen, T. Katsekpor, and K. Doku-Amponsah, *Large deviations for spatial telecommunication
systems: The boolean model* (`arXiv:2108.11820`): Polish `CoverageBall D` and `MarkSpace d D`,
`empiricalMarkFiniteMeasure` and `empiricalConnectivityFiniteMeasure`, the conditional Bernoulli
Markov kernel `condConnectivityKernel` and joint network law `jointBooleanNetworkLaw`, the Poisson
void-probability identity `poissonMeasure_pos_eq_connectionProb` and uniform critical scaling
`tendstoUniformly_mul_connectionProb`, symmetric rate functions `conditionalSymmRate` and
`jointSymmRate`, and 3D overlapping/disjoint coverage-ball witnesses.

## Source correspondence

- `main.tex`: Section 2.1 (`main.tex:287-380`),
  Theorem `\label{thm:main}` (`main.tex:397-416`), Corollary `\label{cor:main}`
  (`main.tex:421-440`), and Lemma `\label{thm:Main2}` (`main.tex:588-602`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2108_11820

/-! ### 1. Coverage balls, Polish metric/Borel structure, and Euclidean ball geometry -/

section CoverageBalls

variable {d : ℕ}

/-- A coverage ball $B(x, r) \subseteq D$ centered at $x \in D$ with positive radius $r > 0$. -/
@[ext]
structure CoverageBall (D : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Center location $x \in D$ of the device/user. -/
  center : EuclideanSpace ℝ (Fin d)
  /-- Positive coverage radius $r > 0$. -/
  radius : ℝ
  /-- Membership of the center in the communication region $D$. -/
  center_mem : center ∈ D
  /-- Positivity of the coverage radius. -/
  radius_pos : 0 < radius
  /-- Containment of the open ball $B(x, r)$ inside $D$. -/
  subset_domain : Metric.ball center radius ⊆ D

variable {D : Set (EuclideanSpace ℝ (Fin d))}

/-- Center-radius coordinate map `(b.center, b.radius)` into `EuclideanSpace ℝ (Fin d) × ℝ`. -/
def CoverageBall.toProd (b : CoverageBall D) : EuclideanSpace ℝ (Fin d) × ℝ := (b.center, b.radius)

/-- Unapplied definitional expansion of `CoverageBall.toProd`. -/
theorem CoverageBall.toProd_def : CoverageBall.toProd (D := D) = fun b ↦ (b.center, b.radius) := by
  rfl

/-- Coordinate evaluation of `CoverageBall.toProd`. -/
@[simp, grind =] theorem CoverageBall.toProd_apply (b : CoverageBall D) :
    b.toProd = (b.center, b.radius) := by rfl

/-- A coverage ball is uniquely determined by its center and radius. -/
theorem CoverageBall.toProd_injective : Function.Injective (CoverageBall.toProd (D := D)) :=
  fun _ _ h ↦ CoverageBall.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- Metric space structure on `CoverageBall D` induced from `EuclideanSpace ℝ (Fin d) × ℝ`. -/
instance instMetricSpaceCoverageBall : MetricSpace (CoverageBall D) :=
  MetricSpace.induced CoverageBall.toProd CoverageBall.toProd_injective inferInstance

/-- Distance on `CoverageBall D` agrees with product distance on `(center, radius)`. -/
theorem CoverageBall.dist_eq (b₁ b₂ : CoverageBall D) :
    dist b₁ b₂ = dist b₁.toProd b₂.toProd := by rfl

/-- `CoverageBall.toProd` is a topological inducing map. -/
theorem CoverageBall.isInducing_toProd : Topology.IsInducing (CoverageBall.toProd (D := D)) :=
  ⟨rfl⟩

/-- Second-countability of `CoverageBall D`. -/
instance instSecondCountableTopologyCoverageBall : SecondCountableTopology (CoverageBall D) :=
  (CoverageBall.isInducing_toProd (D := D)).secondCountableTopology

/-- Every `CoverageBall D` is a Polish space, embedding isometrically as a closed subset of
$\{(x, r) \in \mathbb{R}^d \times \mathbb{R} : r > 0\}$. -/
instance instPolishSpaceCoverageBall : PolishSpace (CoverageBall D) := by
  let U : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {p | 0 < p.2}
  have _ : PolishSpace U := (isOpen_lt continuous_const continuous_snd).polishSpace
  let f : CoverageBall D → U := fun b ↦ ⟨b.toProd, b.radius_pos⟩
  have hf_isom : Isometry f := fun _ _ ↦ rfl
  have hrange : Set.range f = ⋂ (y : EuclideanSpace ℝ (Fin d)) (_ : y ∉ D),
      {u : U | u.1.2 ≤ dist y u.1.1} := by
    ext ⟨⟨x, r⟩, hr⟩
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq, f, Subtype.mk.injEq,
      CoverageBall.toProd_apply, Prod.mk.injEq]
    refine ⟨fun ⟨b, hbx, hbr⟩ y hyD ↦ ?_, fun h ↦ ?_⟩
    · subst hbx hbr; exact not_lt.mp fun hy ↦ hyD (b.subset_domain hy)
    · have hsub : Metric.ball x r ⊆ D := fun y hy ↦ by
        by_contra hyD; exact not_lt_of_ge (h y hyD) hy
      exact ⟨⟨x, r, hsub (Metric.mem_ball_self hr), hr, hsub⟩, rfl, rfl⟩
  have hclosed : IsClosed (Set.range f) := hrange ▸ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_snd.comp continuous_subtype_val)
      (continuous_const.dist (continuous_fst.comp continuous_subtype_val))
  exact (Topology.IsClosedEmbedding.mk hf_isom.isEmbedding hclosed).polishSpace

/-- Borel measurable space on `CoverageBall D`. -/
instance instMeasurableSpaceCoverageBall : MeasurableSpace (CoverageBall D) := borel _

/-- `CoverageBall D` carries its Borel $\sigma$-algebra. -/
instance instBorelSpaceCoverageBall : BorelSpace (CoverageBall D) := ⟨rfl⟩

/-- Continuity of `CoverageBall.center`. -/
@[fun_prop] theorem CoverageBall.continuous_center : Continuous (CoverageBall.center (D := D)) :=
  continuous_fst.comp (CoverageBall.isInducing_toProd (D := D)).continuous

/-- Continuity of `CoverageBall.radius`. -/
@[fun_prop] theorem CoverageBall.continuous_radius : Continuous (CoverageBall.radius (D := D)) :=
  continuous_snd.comp (CoverageBall.isInducing_toProd (D := D)).continuous

/-- The underlying open ball $B(x, r) \subseteq \mathbb{R}^d$ of a coverage ball. -/
def CoverageBall.toSet (b : CoverageBall D) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.ball b.center b.radius

/-- Definitional unfolding of `CoverageBall.toSet`. -/
theorem CoverageBall.toSet_def (b : CoverageBall D) : b.toSet = Metric.ball b.center b.radius := by
  rfl

/-- Membership in `b.toSet`. -/
@[simp, grind =] theorem CoverageBall.mem_toSet_iff (b : CoverageBall D)
    (y : EuclideanSpace ℝ (Fin d)) : y ∈ b.toSet ↔ dist y b.center < b.radius := by
  rw [CoverageBall.toSet_def, Metric.mem_ball]

/-- Every coverage ball is an open subset of $\mathbb{R}^d$. -/
theorem CoverageBall.isOpen_toSet (b : CoverageBall D) : IsOpen b.toSet :=
  b.toSet_def ▸ Metric.isOpen_ball

/-- Every coverage ball is a Borel measurable subset of $\mathbb{R}^d$. -/
theorem CoverageBall.measurableSet_toSet (b : CoverageBall D) : MeasurableSet b.toSet :=
  b.isOpen_toSet.measurableSet

/-- Every coverage ball contains its center and is therefore nonempty. -/
theorem CoverageBall.nonempty_toSet (b : CoverageBall D) : b.toSet.Nonempty :=
  b.toSet_def ▸ ⟨b.center, Metric.mem_ball_self b.radius_pos⟩

/-- Every coverage ball is contained in $D$. -/
theorem CoverageBall.toSet_subset (b : CoverageBall D) : b.toSet ⊆ D :=
  b.toSet_def ▸ b.subset_domain

/-- Minkowski difference of two coverage balls equals `Metric.ball (c₁ - c₂) (r₁ + r₂)`. -/
theorem CoverageBall.toSet_sub_toSet (b₁ b₂ : CoverageBall D) :
    b₁.toSet - b₂.toSet = Metric.ball (b₁.center - b₂.center) (b₁.radius + b₂.radius) := by
  ext w; rw [Set.mem_sub, Metric.mem_ball]; refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    rw [CoverageBall.mem_toSet_iff] at hz₁ hz₂
    calc dist (z₁ - z₂) (b₁.center - b₂.center)
        = ‖(z₁ - b₁.center) - (z₂ - b₂.center)‖ := by rw [dist_eq_norm]; congr 1; abel
      _ ≤ ‖z₁ - b₁.center‖ + ‖z₂ - b₂.center‖ := norm_sub_le _ _
      _ = dist z₁ b₁.center + dist z₂ b₂.center := by rw [← dist_eq_norm, ← dist_eq_norm]
      _ < b₁.radius + b₂.radius := add_lt_add hz₁ hz₂
  · have hr : 0 < b₁.radius + b₂.radius := add_pos b₁.radius_pos b₂.radius_pos
    let v : EuclideanSpace ℝ (Fin d) := w - (b₁.center - b₂.center)
    have hv : ‖v‖ < b₁.radius + b₂.radius := by rwa [← dist_eq_norm]
    let t₁ : ℝ := b₁.radius / (b₁.radius + b₂.radius)
    let t₂ : ℝ := b₂.radius / (b₁.radius + b₂.radius)
    refine ⟨b₁.center + t₁ • v, ?_, b₂.center - t₂ • v, ?_, ?_⟩
    · rw [CoverageBall.mem_toSet_iff, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg b₁.radius_pos.le hr.le)]
      exact (mul_lt_mul_of_pos_left hv (div_pos b₁.radius_pos hr)).trans_eq
        (div_mul_cancel₀ _ hr.ne')
    · rw [CoverageBall.mem_toSet_iff, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (div_nonneg b₂.radius_pos.le hr.le)]
      exact (mul_lt_mul_of_pos_left hv (div_pos b₂.radius_pos hr)).trans_eq
        (div_mul_cancel₀ _ hr.ne')
    · have ht : t₁ + t₂ = 1 := by dsimp only [t₁, t₂]; rw [← add_div, div_self hr.ne']
      calc (b₁.center + t₁ • v) - (b₂.center - t₂ • v)
          = (b₁.center - b₂.center) + (t₁ + t₂) • v := by rw [add_smul]; abel
        _ = w := by rw [ht, one_smul]; exact add_sub_cancel _ _

/-- In positive dimension $d \ge 1$, every coverage ball in bounded $D$ has `radius ≤ diam D`. -/
theorem CoverageBall.radius_le_diam [NeZero d]
    (hD : Bornology.IsBounded D) (b : CoverageBall D) : b.radius ≤ Metric.diam D := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  by_contra hlt; push Not at hlt
  let r' : ℝ := (Metric.diam D + b.radius) / 2
  have hr'_pos : 0 < r' :=
    div_pos (by linarith [Metric.diam_nonneg (s := D), b.radius_pos]) two_pos
  have hr'_lt : r' < b.radius := by dsimp only [r']; linarith
  have hmem : b.center + r' • e₀ ∈ D := b.subset_domain <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀, mul_one,
      Real.norm_of_nonneg hr'_pos.le]
    exact hr'_lt
  have hle := Metric.dist_le_diam_of_mem hD hmem b.center_mem
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he₀, mul_one,
    Real.norm_of_nonneg hr'_pos.le] at hle
  dsimp only [r'] at hle; linarith

/-- Lebesgue volume of an open ball of nonnegative radius $r$ in $\mathbb{R}^3$. -/
theorem volume_ball_fin_three_eq (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (4 / 3 * Real.pi * r ^ 3) := by
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (pow_nonneg hr 3)]
  congr 1; ring

/-- Lebesgue volume of `b₁.toSet - b₂.toSet` in $\mathbb{R}^3$. -/
theorem CoverageBall.volume_toSet_sub_toSet_fin_three {D : Set (EuclideanSpace ℝ (Fin 3))}
    (b₁ b₂ : CoverageBall D) :
    volume (b₁.toSet - b₂.toSet) =
      ENNReal.ofReal (4 / 3 * Real.pi * (b₁.radius + b₂.radius) ^ 3) := by
  rw [b₁.toSet_sub_toSet]
  exact volume_ball_fin_three_eq _ (add_pos b₁.radius_pos b₂.radius_pos).le

/-- Two coverage balls $b_1, b_2$ are connected iff $b_1 \cap b_2 \neq \emptyset$. -/
def isConnectedBall (b₁ b₂ : CoverageBall D) : Prop := (b₁.toSet ∩ b₂.toSet).Nonempty

/-- Definitional unfolding of `isConnectedBall`. -/
theorem isConnectedBall_def (b₁ b₂ : CoverageBall D) :
    isConnectedBall b₁ b₂ ↔ (b₁.toSet ∩ b₂.toSet).Nonempty := by rfl

/-- Boolean connectivity is symmetric. -/
theorem isConnectedBall_comm (b₁ b₂ : CoverageBall D) :
    isConnectedBall b₁ b₂ ↔ isConnectedBall b₂ b₁ := by simp only [isConnectedBall_def, inter_comm]

/-- A coverage ball is always connected to itself. -/
@[simp]
theorem isConnectedBall_self (b : CoverageBall D) : isConnectedBall b b := by
  simpa [isConnectedBall_def] using b.nonempty_toSet

/-- Two open Euclidean balls intersect iff $\mathrm{dist}(x_1, x_2) < r_1 + r_2$. -/
theorem isConnectedBall_iff_dist_lt (b₁ b₂ : CoverageBall D) :
    isConnectedBall b₁ b₂ ↔ dist b₁.center b₂.center < b₁.radius + b₂.radius := by
  have h0 : isConnectedBall b₁ b₂ ↔ (0 : EuclideanSpace ℝ (Fin d)) ∈ b₁.toSet - b₂.toSet := by
    rw [isConnectedBall_def, Set.mem_sub]
    exact ⟨fun ⟨z, hz₁, hz₂⟩ ↦ ⟨z, hz₁, z, hz₂, sub_self z⟩,
      fun ⟨z₁, hz₁, z₂, hz₂, hsub⟩ ↦ ⟨z₁, hz₁, sub_eq_zero.mp hsub ▸ hz₂⟩⟩
  rw [h0, b₁.toSet_sub_toSet, Metric.mem_ball, dist_zero_left, norm_sub_rev, ← dist_eq_norm,
    dist_comm b₂.center b₁.center]

/-- Polish mark space $\mathbb{R}^d \times \mathcal{B}(D)$ of locations and coverage balls. -/
abbrev MarkSpace (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d))) : Type :=
  EuclideanSpace ℝ (Fin d) × CoverageBall D

end CoverageBalls

/-! ### 2. Empirical mark and connectivity measures (`Measure` and `FiniteMeasure`) -/

section EmpiricalMeasures

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {ι : Type*}

private lemma finset_sum_measure_apply {α β : Type*} [MeasurableSpace α]
    (s : Finset β) (f : β → Measure α) (S : Set α) : (∑ b ∈ s, f b) S = ∑ b ∈ s, f b S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma toReal_ofReal_eq_coe_toNNReal (x : ℝ) :
    (ENNReal.ofReal x).toReal = (Real.toNNReal x : ℝ) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [ENNReal.toReal_ofReal hx, Real.coe_toNNReal x hx]
  · rw [ENNReal.ofReal_of_nonpos hx.le, Real.toNNReal_of_nonpos hx.le]; simp

private def diracFiniteMeasure {Z : Type*} [MeasurableSpace Z] (z : Z) : FiniteMeasure Z :=
  ⟨Measure.dirac z, inferInstance⟩

@[simp]
private lemma toMeasure_diracFiniteMeasure {Z : Type*} [MeasurableSpace Z] (z : Z) :
    (diracFiniteMeasure z : Measure Z) = Measure.dirac z := rfl

private lemma measurable_finiteMeasure_of_toMeasure {α Z : Type*} [MeasurableSpace α]
    [MeasurableSpace Z] {f : α → FiniteMeasure Z}
    (hf : Measurable (fun a ↦ (f a : Measure Z))) : Measurable f :=
  Measurable.subtype_mk hf

/-- Empirical mark measure $L_1^o = \lambda^{-1} \sum_{i \in s} \delta_{(X_i, B_i)}$. -/
def empiricalMarkMeasure (lam : ℝ) (s : Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin d)) (B : ι → CoverageBall D) :
    Measure (EuclideanSpace ℝ (Fin d) × CoverageBall D) :=
  ENNReal.ofReal lam⁻¹ • ∑ i ∈ s, Measure.dirac (X i, B i)

/-- Definitional expansion of `empiricalMarkMeasure`. -/
theorem empiricalMarkMeasure_def (lam : ℝ) (s : Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin d)) (B : ι → CoverageBall D) :
    empiricalMarkMeasure lam s X B =
      ENNReal.ofReal lam⁻¹ • ∑ i ∈ s, Measure.dirac (X i, B i) := by rfl

/-- Evaluation of `empiricalMarkMeasure` on any set `A`. -/
@[simp]
theorem empiricalMarkMeasure_apply (lam : ℝ) (s : Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin d)) (B : ι → CoverageBall D)
    (A : Set (EuclideanSpace ℝ (Fin d) × CoverageBall D)) :
    empiricalMarkMeasure lam s X B A =
      ENNReal.ofReal lam⁻¹ * ∑ i ∈ s, A.indicator 1 (X i, B i) := by
  rw [empiricalMarkMeasure_def, smul_apply, smul_eq_mul, finset_sum_measure_apply]; simp

/-- For $\lambda > 0$, the total mass of `empiricalMarkMeasure` equals $|s| / \lambda$. -/
theorem empiricalMarkMeasure_univ {lam : ℝ} (hlam : 0 < lam) (s : Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin d)) (B : ι → CoverageBall D) :
    empiricalMarkMeasure lam s X B Set.univ = ENNReal.ofReal ((s.card : ℝ) / lam) := by
  rw [empiricalMarkMeasure_apply]
  simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le), ENNReal.ofReal_natCast]

/-- Empirical connectivity measure summed over distinct intersecting pairs $i \neq j$. -/
def empiricalConnectivityMeasure (lam : ℝ) (s : Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin d)) (B : ι → CoverageBall D) :
    Measure ((EuclideanSpace ℝ (Fin d) × CoverageBall D) ×
      (EuclideanSpace ℝ (Fin d) × CoverageBall D)) :=
  let _ := Classical.decPred (fun p : ι × ι ↦ p.1 ≠ p.2 ∧ isConnectedBall (B p.1) (B p.2))
  ENNReal.ofReal lam⁻¹ •
    ∑ p ∈ (s ×ˢ s).filter (fun p ↦ p.1 ≠ p.2 ∧ isConnectedBall (B p.1) (B p.2)),
      Measure.dirac ((X p.1, B p.1), (X p.2, B p.2))

/-- Endpoint swap symmetry of `empiricalConnectivityMeasure`. -/
theorem map_swap_empiricalConnectivityMeasure (lam : ℝ) (s : Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin d)) (B : ι → CoverageBall D) :
    (empiricalConnectivityMeasure lam s X B).map Prod.swap =
      empiricalConnectivityMeasure lam s X B := by
  classical
  ext S hS; rw [Measure.map_apply measurable_swap hS, empiricalConnectivityMeasure]
  simp only [smul_apply, smul_eq_mul, finset_sum_measure_apply,
    Measure.dirac_apply' _ hS, Measure.dirac_apply' _ (measurable_swap hS)]
  congr 1
  refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1.symm, (isConnectedBall_comm _ _).mp hp.2.2⟩
  · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨(p.2, p.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1.symm, (isConnectedBall_comm _ _).mp hp.2.2⟩

private lemma measurable_of_nat_fst {Y β : Type*} [MeasurableSpace Y] [MeasurableSpace β]
    {f : ℕ × Y → β} (hf : ∀ k : ℕ, Measurable (fun y ↦ f (k, y))) : Measurable f := by
  intro S hS
  have heq : f ⁻¹' S = ⋃ k : ℕ, ({k} : Set ℕ) ×ˢ ((fun y ↦ f (k, y)) ⁻¹' S) := by ext ⟨k, y⟩; simp
  rw [heq]; exact MeasurableSet.iUnion fun k ↦ (MeasurableSet.singleton k).prod (hf k hS)

variable {Z : Type*} [MeasurableSpace Z]

/-- Tuple-indexed `FiniteMeasure` empirical mark measure on `Z`. -/
def empiricalMarkFiniteMeasure (lam : ℝ) (k : ℕ) (z : ℕ → Z) : FiniteMeasure Z :=
  Real.toNNReal lam⁻¹ • ∑ i ∈ Finset.range k, diracFiniteMeasure (z i)

/-- Coercion of `empiricalMarkFiniteMeasure` to `Measure Z`. -/
@[simp]
theorem empiricalMarkFiniteMeasure_toMeasure (lam : ℝ) (k : ℕ) (z : ℕ → Z) :
    (empiricalMarkFiniteMeasure lam k z : Measure Z) =
      ENNReal.ofReal lam⁻¹ • ∑ i ∈ Finset.range k, Measure.dirac (z i) := by
  ext S _; rw [empiricalMarkFiniteMeasure, FiniteMeasure.toMeasure_smul,
    FiniteMeasure.toMeasure_sum]
  simp only [smul_apply, smul_eq_mul, finset_sum_measure_apply, toMeasure_diracFiniteMeasure]; rfl

/-- Joint measurability of `(k, z) ↦ empiricalMarkFiniteMeasure lam k z`. -/
theorem measurable_empiricalMarkFiniteMeasure (lam : ℝ) :
    Measurable (fun cfg : ℕ × (ℕ → Z) ↦ empiricalMarkFiniteMeasure lam cfg.1 cfg.2) := by
  refine measurable_of_nat_fst fun k ↦ measurable_finiteMeasure_of_toMeasure ?_
  simp_rw [empiricalMarkFiniteMeasure_toMeasure]
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  simp_rw [smul_apply, smul_eq_mul, finset_sum_measure_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    (Measure.measurable_coe hS).comp (Measure.measurable_dirac.comp (measurable_pi_apply i)))

/-- Symmetric `FiniteMeasure` connectivity measure of an undirected graph `A` on `Fin k`. -/
def connFiniteMeasureOfEdges (lam : ℝ) (k : ℕ) (z : ℕ → Z)
    (A : {e : Fin k × Fin k // e.1 < e.2} → Bool) : FiniteMeasure (Z × Z) :=
  Real.toNNReal lam⁻¹ • ∑ e : {e : Fin k × Fin k // e.1 < e.2},
    if A e then diracFiniteMeasure (z e.1.1, z e.1.2) + diracFiniteMeasure (z e.1.2, z e.1.1) else 0

/-- Coercion of `connFiniteMeasureOfEdges` to `Measure (Z × Z)`. -/
@[simp]
theorem connFiniteMeasureOfEdges_toMeasure (lam : ℝ) (k : ℕ) (z : ℕ → Z)
    (A : {e : Fin k × Fin k // e.1 < e.2} → Bool) :
    (connFiniteMeasureOfEdges lam k z A : Measure (Z × Z)) =
      ENNReal.ofReal lam⁻¹ • ∑ e : {e : Fin k × Fin k // e.1 < e.2},
        if A e then Measure.dirac (z e.1.1, z e.1.2) + Measure.dirac (z e.1.2, z e.1.1)
        else 0 := by
  ext S _; rw [connFiniteMeasureOfEdges, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_sum]
  simp only [smul_apply, smul_eq_mul, finset_sum_measure_apply]
  change ENNReal.ofReal lam⁻¹ * _ = ENNReal.ofReal lam⁻¹ * _; congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs
  · simp [FiniteMeasure.toMeasure_add]
  · simp

/-- Tuple-indexed `FiniteMeasure` empirical connectivity measure on `Z × Z`. -/
def empiricalConnectivityFiniteMeasure (lam : ℝ) (k : ℕ) (z : ℕ → Z) (adj : ℕ → ℕ → Bool) :
    FiniteMeasure (Z × Z) :=
  connFiniteMeasureOfEdges lam k z (fun e ↦ adj e.1.1 e.1.2)

/-- Definitional expansion of `empiricalConnectivityFiniteMeasure`. -/
theorem empiricalConnectivityFiniteMeasure_def (lam : ℝ) (k : ℕ) (z : ℕ → Z)
    (adj : ℕ → ℕ → Bool) : empiricalConnectivityFiniteMeasure lam k z adj =
      connFiniteMeasureOfEdges lam k z (fun e ↦ adj e.1.1 e.1.2) := by rfl

/-- Swap symmetry of `connFiniteMeasureOfEdges`. -/
theorem map_swap_connFiniteMeasureOfEdges (lam : ℝ) (k : ℕ) (z : ℕ → Z)
    (A : {e : Fin k × Fin k // e.1 < e.2} → Bool) :
    (connFiniteMeasureOfEdges lam k z A : Measure (Z × Z)).map Prod.swap =
      (connFiniteMeasureOfEdges lam k z A : Measure (Z × Z)) := by
  ext S hS; rw [Measure.map_apply measurable_swap hS, connFiniteMeasureOfEdges_toMeasure]
  simp only [smul_apply, smul_eq_mul, finset_sum_measure_apply]; congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs
  · rw [add_apply, add_apply, Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hS,
      Measure.dirac_apply' _ (measurable_swap hS), Measure.dirac_apply' _ (measurable_swap hS)]
    by_cases h1 : (z e.1.2, z e.1.1) ∈ S <;> by_cases h2 : (z e.1.1, z e.1.2) ∈ S <;>
      simp [h1, h2, add_comm]
  · simp

/-- Swap symmetry of `empiricalConnectivityFiniteMeasure`. -/
theorem map_swap_empiricalConnectivityFiniteMeasure (lam : ℝ) (k : ℕ) (z : ℕ → Z)
    (adj : ℕ → ℕ → Bool) :
    (empiricalConnectivityFiniteMeasure lam k z adj : Measure (Z × Z)).map Prod.swap =
      (empiricalConnectivityFiniteMeasure lam k z adj : Measure (Z × Z)) := by
  rw [empiricalConnectivityFiniteMeasure_def]; exact map_swap_connFiniteMeasureOfEdges lam k z _

/-- Cardinality of strictly ordered pairs $0 \le i < j < k$ equals $\binom{k}{2}$. -/
theorem card_offDiagPairs (k : ℕ) :
    Fintype.card {e : Fin k × Fin k // e.1 < e.2} = k.choose 2 := by
  induction k with
  | zero =>
    simp only [Nat.choose_zero_succ]
    exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨⟨i, _⟩, _⟩ ↦ Fin.elim0 i⟩
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, ← ih]
    let eSplit : {e : Fin (k + 1) × Fin (k + 1) // e.1 < e.2} ≃
        {e : Fin k × Fin k // e.1 < e.2} ⊕ Fin k :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
          if hj : (j : ℕ) < k then Sum.inl ⟨(⟨i, lt_trans hij hj⟩, ⟨j, hj⟩), hij⟩
          else Sum.inr ⟨i, lt_of_lt_of_le hij (Nat.le_of_lt_succ j.2)⟩
        invFun := Sum.elim (fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨(i.castSucc, j.castSucc), hij⟩)
          (fun i ↦ ⟨(i.castSucc, Fin.last k), i.2⟩)
        left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
          dsimp only; split_ifs with hj
          · exact Subtype.ext (Prod.ext rfl rfl)
          · exact Subtype.ext (Prod.ext rfl
              (Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.2) (not_lt.mp hj)).symm))
        right_inv := fun x ↦ by
          rcases x with ⟨⟨i, j⟩, hij⟩ | i <;> dsimp only <;> split_ifs with hj
          · exact congrArg Sum.inl (Subtype.ext (Prod.ext rfl rfl))
          · exact absurd j.2 hj
          · exact absurd hj (lt_irrefl k)
          · rfl }
    rw [Fintype.card_congr eSplit, Fintype.card_sum, Fintype.card_fin, add_comm]

/-- Total mass bound `(connFiniteMeasureOfEdges lam k z A).mass ≤ toNNReal lam⁻¹ * 2 * k.choose 2`.
-/
theorem connFiniteMeasureOfEdges_mass_le (lam : ℝ) (k : ℕ) (z : ℕ → Z)
    (A : {e : Fin k × Fin k // e.1 < e.2} → Bool) :
    (connFiniteMeasureOfEdges lam k z A).mass ≤
      Real.toNNReal lam⁻¹ * (2 * k.choose 2 : ℝ≥0) := by
  rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, connFiniteMeasureOfEdges_toMeasure]
  simp only [smul_apply, smul_eq_mul, finset_sum_measure_apply, ENNReal.coe_mul]
  change ENNReal.ofReal lam⁻¹ * _ ≤ ENNReal.ofReal lam⁻¹ * _
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  calc (∑ e : {e : Fin k × Fin k // e.1 < e.2},
        (if A e = true then Measure.dirac (z e.1.1, z e.1.2) + Measure.dirac (z e.1.2, z e.1.1)
        else 0) Set.univ)
      ≤ ∑ _e : {e : Fin k × Fin k // e.1 < e.2}, (2 : ℝ≥0∞) := by
        refine Finset.sum_le_sum fun e _ ↦ ?_; split_ifs
        · norm_num
        · simp
    _ = ↑(2 * (k.choose 2 : ℝ≥0)) := by
        simp [Finset.sum_const, nsmul_eq_mul, card_offDiagPairs, mul_comm]

end EmpiricalMeasures

/-! ### 3. Conditional Bernoulli connectivity kernel and joint Boolean network law -/

section ConditionalKernelAndJointLaw

/-- Clamping of a real number into $[0, 1]$. -/
def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Unapplied definitional expansion of `clamp01`. -/
theorem clamp01_def : clamp01 = fun x ↦ max 0 (min 1 x) := by rfl

/-- Evaluation of `clamp01`. -/
@[simp, grind =] theorem clamp01_apply (x : ℝ) : clamp01 x = max 0 (min 1 x) := by rfl

/-- `clamp01` is nonnegative. -/
theorem clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x := by rw [clamp01_apply]; exact le_max_left 0 _

/-- `clamp01` is at most `1`. -/
theorem clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 :=
  clamp01_apply x ▸ max_le zero_le_one (min_le_left 1 x)

/-- `clamp01` is the identity on $[0, 1]$. -/
theorem clamp01_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : clamp01 x = x := by
  rw [clamp01_apply, min_eq_right hx1, max_eq_right hx0]

/-- Measurability of `clamp01`. -/
@[fun_prop] theorem measurable_clamp01 : Measurable clamp01 :=
  clamp01_def ▸ (continuous_const.max (continuous_const.min continuous_id)).measurable

variable {Z : Type*}

/-- Independent Bernoulli product probability of an undirected graph `A` on `Fin k`. -/
def edgeGraphWeight (p : Z → Z → ℝ) (k : ℕ) (z : ℕ → Z)
    (A : {e : Fin k × Fin k // e.1 < e.2} → Bool) : ℝ :=
  ∏ e : {e : Fin k × Fin k // e.1 < e.2},
    if A e then clamp01 (p (z e.1.1) (z e.1.2)) else 1 - clamp01 (p (z e.1.1) (z e.1.2))

/-- Definitional expansion of `edgeGraphWeight`. -/
theorem edgeGraphWeight_def (p : Z → Z → ℝ) (k : ℕ) (z : ℕ → Z)
    (A : {e : Fin k × Fin k // e.1 < e.2} → Bool) : edgeGraphWeight p k z A =
      ∏ e : {e : Fin k × Fin k // e.1 < e.2},
        if A e then clamp01 (p (z e.1.1) (z e.1.2)) else 1 - clamp01 (p (z e.1.1) (z e.1.2)) := by
  rfl

/-- Nonnegativity of `edgeGraphWeight`. -/
theorem edgeGraphWeight_nonneg (p : Z → Z → ℝ) (k : ℕ) (z : ℕ → Z)
    (A : {e : Fin k × Fin k // e.1 < e.2} → Bool) : 0 ≤ edgeGraphWeight p k z A := by
  rw [edgeGraphWeight_def]; refine Finset.prod_nonneg fun e _ ↦ ?_; split_ifs
  · exact clamp01_nonneg _
  · exact sub_nonneg.mpr (clamp01_le_one _)

/-- Bernoulli graph weights over all undirected graphs on $k$ vertices sum to $1$. -/
theorem sum_edgeGraphWeight (p : Z → Z → ℝ) (k : ℕ) (z : ℕ → Z) :
    ∑ A : ({e : Fin k × Fin k // e.1 < e.2} → Bool), edgeGraphWeight p k z A = 1 := by
  simp_rw [edgeGraphWeight_def]
  have hps := (Fintype.prod_sum (fun (e : {e : Fin k × Fin k // e.1 < e.2}) (b : Bool) ↦
    if b then clamp01 (p (z e.1.1) (z e.1.2)) else 1 - clamp01 (p (z e.1.1) (z e.1.2)))).symm
  refine hps.trans (Finset.prod_eq_one fun e _ ↦ ?_); rw [Fintype.sum_bool]; simp

variable [MeasurableSpace Z]

/-- Conditional law of $L_2^o$ given $(k, z)$ as a finite Bernoulli mixture on `FiniteMeasure`. -/
def condConnectivityLaw (lam : ℝ) (p : Z → Z → ℝ) (k : ℕ) (z : ℕ → Z) :
    Measure (FiniteMeasure (Z × Z)) :=
  ∑ A : ({e : Fin k × Fin k // e.1 < e.2} → Bool),
    ENNReal.ofReal (edgeGraphWeight p k z A) • Measure.dirac (connFiniteMeasureOfEdges lam k z A)

/-- Definitional expansion of `condConnectivityLaw`. -/
theorem condConnectivityLaw_def (lam : ℝ) (p : Z → Z → ℝ) (k : ℕ) (z : ℕ → Z) :
    condConnectivityLaw lam p k z = ∑ A : ({e : Fin k × Fin k // e.1 < e.2} → Bool),
      ENNReal.ofReal (edgeGraphWeight p k z A) •
        Measure.dirac (connFiniteMeasureOfEdges lam k z A) := by rfl

/-- At $k = 0$, `condConnectivityLaw` is the Dirac mass at `0`. -/
@[simp]
theorem condConnectivityLaw_zero (lam : ℝ) (p : Z → Z → ℝ) (z : ℕ → Z) :
    condConnectivityLaw lam p 0 z = Measure.dirac 0 := by
  let a0 : {e : Fin 0 × Fin 0 // e.1 < e.2} → Bool := fun e ↦ Fin.elim0 e.1.1
  have huniv : (Finset.univ : Finset ({e : Fin 0 × Fin 0 // e.1 < e.2} → Bool)) = {a0} := by
    ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext e; exact Fin.elim0 e.1.1
  rw [condConnectivityLaw_def, huniv, Finset.sum_singleton]
  have hw : edgeGraphWeight p 0 z a0 = 1 := by
    rw [edgeGraphWeight_def]; exact Finset.prod_eq_one fun e _ ↦ Fin.elim0 e.1.1
  have hm : connFiniteMeasureOfEdges lam 0 z a0 = 0 := by
    rw [connFiniteMeasureOfEdges]
    have hs : (∑ e : {e : Fin 0 × Fin 0 // e.1 < e.2},
        if a0 e then diracFiniteMeasure (z e.1.1, z e.1.2) + diracFiniteMeasure (z e.1.2, z e.1.1)
        else 0) = 0 := Finset.sum_eq_zero fun e _ ↦ Fin.elim0 e.1.1
    rw [hs, smul_zero]
  rw [hw, hm, ENNReal.ofReal_one, one_smul]

/-- `condConnectivityLaw` is always a probability measure. -/
instance instIsProbabilityMeasureCondConnectivityLaw (lam : ℝ) (p : Z → Z → ℝ) (k : ℕ)
    (z : ℕ → Z) : IsProbabilityMeasure (condConnectivityLaw lam p k z) where
  measure_univ := by
    rw [condConnectivityLaw_def, finset_sum_measure_apply]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun A _ ↦ edgeGraphWeight_nonneg p k z A),
      sum_edgeGraphWeight, ENNReal.ofReal_one]

/-- `condConnectivityLaw` assigns zero mass outside any measurable set containing all graph edge
measures. -/
theorem condConnectivityLaw_compl_eq_zero (lam : ℝ) (p : Z → Z → ℝ) (k : ℕ) (z : ℕ → Z)
    {S : Set (FiniteMeasure (Z × Z))} (hS : MeasurableSet S)
    (hmem : ∀ A, connFiniteMeasureOfEdges lam k z A ∈ S) :
    condConnectivityLaw lam p k z Sᶜ = 0 := by
  rw [condConnectivityLaw_def, finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left]
  intro A
  rw [Measure.dirac_apply' _ hS.compl, Set.indicator_of_notMem (not_not.mpr (hmem A)), mul_zero]

/-- `condConnectivityLaw` puts zero mass outside measures of mass at most
`Real.toNNReal lam⁻¹ * (2 * k.choose 2)`. -/
theorem condConnectivityLaw_compl_mass_le_eq_zero (lam : ℝ) (p : Z → Z → ℝ) (k : ℕ) (z : ℕ → Z) :
    condConnectivityLaw lam p k z
      {nu : FiniteMeasure (Z × Z) |
        nu.mass ≤ Real.toNNReal lam⁻¹ * (2 * k.choose 2 : ℝ≥0)}ᶜ = 0 := by
  refine condConnectivityLaw_compl_eq_zero lam p k z ?_ (connFiniteMeasureOfEdges_mass_le lam k z)
  have heq : {nu : FiniteMeasure (Z × Z) |
      nu.mass ≤ Real.toNNReal lam⁻¹ * (2 * k.choose 2 : ℝ≥0)} =
      {nu : FiniteMeasure (Z × Z) | (nu : Measure (Z × Z)) Set.univ ≤
        ((Real.toNNReal lam⁻¹ * (2 * k.choose 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞)} := by
    ext nu; simp [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
  rw [heq]
  exact measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe)
    measurable_const

/-- `condConnectivityLaw` puts zero mass outside symmetric measures bounded by
`Real.toNNReal lam⁻¹ * (2 * k.choose 2)` when singletons in `FiniteMeasure (Z × Z)` are
measurable. -/
theorem condConnectivityLaw_compl_support_eq_zero
    [MeasurableSingletonClass (FiniteMeasure (Z × Z))]
    (lam : ℝ) (p : Z → Z → ℝ) (k : ℕ) (z : ℕ → Z) :
    condConnectivityLaw lam p k z
      {nu : FiniteMeasure (Z × Z) |
        (nu : Measure (Z × Z)).map Prod.swap = (nu : Measure (Z × Z)) ∧
          nu.mass ≤ Real.toNNReal lam⁻¹ * (2 * k.choose 2 : ℝ≥0)}ᶜ = 0 := by
  rw [condConnectivityLaw_def, finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left]
  intro A
  have hmem : connFiniteMeasureOfEdges lam k z A ∈
      {nu : FiniteMeasure (Z × Z) |
        (nu : Measure (Z × Z)).map Prod.swap = (nu : Measure (Z × Z)) ∧
          nu.mass ≤ Real.toNNReal lam⁻¹ * (2 * k.choose 2 : ℝ≥0)} :=
    ⟨map_swap_connFiniteMeasureOfEdges lam k z A, connFiniteMeasureOfEdges_mass_le lam k z A⟩
  rw [Measure.dirac_apply, Set.indicator_of_notMem (not_not.mpr hmem), mul_zero]

private lemma integral_finset_sum_dirac {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (x : ι → α) {F : α → ℝ} (hF : Measurable F) :
    Integrable F (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) ∧
      ∫ a, F a ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) =
        ∑ i ∈ s, w i * F (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    have hw₀ : 0 ≤ w i₀ := hw i₀ (Finset.mem_insert_self i₀ s)
    obtain ⟨hint_s, heq_s⟩ := ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
    have hint_0 : Integrable F (ENNReal.ofReal (w i₀) • Measure.dirac (x i₀)) :=
      (integrable_dirac' hF.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀]; refine ⟨hint_0.add_measure hint_s, ?_⟩
    rw [integral_add_measure hint_0 hint_s, heq_s, integral_smul_measure,
      integral_dirac' F (x i₀) hF.stronglyMeasurable, ENNReal.toReal_ofReal hw₀, smul_eq_mul]

/-- Bochner expectation of measurable `F` under `condConnectivityLaw`. -/
theorem integral_condConnectivityLaw (lam : ℝ) (p : Z → Z → ℝ) (k : ℕ) (z : ℕ → Z)
    {F : FiniteMeasure (Z × Z) → ℝ} (hF : Measurable F) :
    ∫ nu, F nu ∂(condConnectivityLaw lam p k z) =
      ∑ A : ({e : Fin k × Fin k // e.1 < e.2} → Bool),
        edgeGraphWeight p k z A * F (connFiniteMeasureOfEdges lam k z A) := by
  rw [condConnectivityLaw_def]
  exact (integral_finset_sum_dirac Finset.univ (fun A _ ↦ edgeGraphWeight_nonneg p k z A)
    (connFiniteMeasureOfEdges lam k z) hF).2

private lemma measurable_integral_finiteMeasure {α : Type*} [MeasurableSpace α]
    {g : α → ℝ} (hg : Measurable g) :
    Measurable (fun nu : FiniteMeasure α ↦ ∫ x, g x ∂(nu : Measure α)) := by
  classical
  have hpos : Measurable (fun μ : Measure α ↦ (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal) :=
    ENNReal.measurable_toReal.comp
      (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hg))
  have hneg : Measurable (fun μ : Measure α ↦ (∫⁻ x, ENNReal.ofReal (-g x) ∂μ).toReal) :=
    ENNReal.measurable_toReal.comp
      (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hg.neg))
  have hset : MeasurableSet {μ : Measure α | ∫⁻ x, ‖g x‖ₑ ∂μ < ∞} :=
    measurableSet_lt (Measure.measurable_lintegral hg.eNorm) measurable_const
  have heq : (fun μ : Measure α ↦ ∫ x, g x ∂μ) = fun μ ↦ if ∫⁻ x, ‖g x‖ₑ ∂μ < ∞ then
      (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal - (∫⁻ x, ENNReal.ofReal (-g x) ∂μ).toReal else 0 := by
    ext μ; split_ifs with hfin
    · exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
        ⟨hg.stronglyMeasurable.aestronglyMeasurable, hfin⟩
    · exact integral_undef fun hint ↦ hfin hint.2
  have hm : Measurable (fun μ : Measure α ↦ ∫ x, g x ∂μ) := by
    rw [heq]; exact Measurable.ite hset (hpos.sub hneg) measurable_const
  exact hm.comp measurable_subtype_coe

private lemma integral_finset_sum_measure_of_integrable {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) {g : α → ℝ} (hg : ∀ i ∈ s, Integrable g (μ i)) :
    Integrable g (∑ i ∈ s, μ i) ∧ ∫ x, g x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, g x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have hi₀_int : Integrable g (μ i₀) := hg i₀ (Finset.mem_insert_self i₀ s)
    rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀]
    exact ⟨hi₀_int.add_measure hs_int, by rw [integral_add_measure hi₀_int hs_int, hs_eq]⟩

/-- Bochner integral of measurable `g : Z × Z → ℝ` against `connFiniteMeasureOfEdges`. -/
theorem integral_connFiniteMeasureOfEdges (lam : ℝ) (k : ℕ) (z : ℕ → Z)
    (A : {e : Fin k × Fin k // e.1 < e.2} → Bool) {g : Z × Z → ℝ} (hg : Measurable g) :
    ∫ q, g q ∂(connFiniteMeasureOfEdges lam k z A : Measure (Z × Z)) =
      (Real.toNNReal lam⁻¹ : ℝ) * ∑ e : {e : Fin k × Fin k // e.1 < e.2},
        if A e then g (z e.1.1, z e.1.2) + g (z e.1.2, z e.1.1) else 0 := by
  rw [connFiniteMeasureOfEdges_toMeasure, integral_smul_measure,
    toReal_ofReal_eq_coe_toNNReal, smul_eq_mul]; congr 1
  have hsum := integral_finset_sum_measure_of_integrable Finset.univ
    (fun e : {e : Fin k × Fin k // e.1 < e.2} ↦
      if A e then Measure.dirac (z e.1.1, z e.1.2) + Measure.dirac (z e.1.2, z e.1.1) else 0)
    (g := g) (fun e _ ↦ by
      split_ifs
      · exact (integrable_dirac' hg.stronglyMeasurable (by simp)).add_measure
          (integrable_dirac' hg.stronglyMeasurable (by simp))
      · exact integrable_zero_measure)
  rw [hsum.2]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs
  · rw [integral_add_measure (integrable_dirac' hg.stronglyMeasurable (by simp))
      (integrable_dirac' hg.stronglyMeasurable (by simp)),
      integral_dirac' g _ hg.stronglyMeasurable, integral_dirac' g _ hg.stronglyMeasurable]
  · simp

/-- Exact conditional MGF factorization of $\int g \, d\pi$ under `condConnectivityLaw`. -/
theorem integral_exp_mul_condConnectivityLaw (lam c : ℝ) (p : Z → Z → ℝ) (k : ℕ) (z : ℕ → Z)
    {g : Z × Z → ℝ} (hg : Measurable g) :
    ∫ nu, Real.exp (c * ∫ q, g q ∂(nu : Measure (Z × Z))) ∂(condConnectivityLaw lam p k z) =
      ∏ e : {e : Fin k × Fin k // e.1 < e.2}, (1 - clamp01 (p (z e.1.1) (z e.1.2)) +
        clamp01 (p (z e.1.1) (z e.1.2)) * Real.exp (c * (Real.toNNReal lam⁻¹ : ℝ) *
          (g (z e.1.1, z e.1.2) + g (z e.1.2, z e.1.1)))) := by
  have hF : Measurable (fun nu : FiniteMeasure (Z × Z) ↦
      Real.exp (c * ∫ q, g q ∂(nu : Measure (Z × Z)))) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_integral_finiteMeasure hg))
  rw [integral_condConnectivityLaw lam p k z hF]
  have hterm : ∀ A : ({e : Fin k × Fin k // e.1 < e.2} → Bool),
      edgeGraphWeight p k z A *
        Real.exp (c * ∫ q, g q ∂(connFiniteMeasureOfEdges lam k z A : Measure (Z × Z))) =
      ∏ e : {e : Fin k × Fin k // e.1 < e.2},
        if A e then clamp01 (p (z e.1.1) (z e.1.2)) *
          Real.exp (c * (Real.toNNReal lam⁻¹ : ℝ) * (g (z e.1.1, z e.1.2) + g (z e.1.2, z e.1.1)))
        else 1 - clamp01 (p (z e.1.1) (z e.1.2)) := fun A ↦ by
    rw [integral_connFiniteMeasureOfEdges lam k z A hg, ← mul_assoc, Finset.mul_sum,
      Real.exp_sum, edgeGraphWeight_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_; split_ifs <;> simp
  simp_rw [hterm]
  have hps := (Fintype.prod_sum (fun (e : {e : Fin k × Fin k // e.1 < e.2}) (b : Bool) ↦
    if b then clamp01 (p (z e.1.1) (z e.1.2)) *
      Real.exp (c * (Real.toNNReal lam⁻¹ : ℝ) * (g (z e.1.1, z e.1.2) + g (z e.1.2, z e.1.1)))
    else 1 - clamp01 (p (z e.1.1) (z e.1.2)))).symm
  refine hps.trans (Finset.prod_congr rfl fun e _ ↦ ?_)
  rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]; ring

/-- Conditional MGF at speed $c = \lambda > 0$. -/
theorem integral_exp_condConnectivityLaw {lam : ℝ} (hlam : 0 < lam) (p : Z → Z → ℝ) (k : ℕ)
    (z : ℕ → Z) {g : Z × Z → ℝ} (hg : Measurable g) :
    ∫ nu, Real.exp (lam * ∫ q, g q ∂(nu : Measure (Z × Z))) ∂(condConnectivityLaw lam p k z) =
      ∏ e : {e : Fin k × Fin k // e.1 < e.2}, (1 - clamp01 (p (z e.1.1) (z e.1.2)) +
        clamp01 (p (z e.1.1) (z e.1.2)) *
          Real.exp (g (z e.1.1, z e.1.2) + g (z e.1.2, z e.1.1))) := by
  rw [integral_exp_mul_condConnectivityLaw lam lam p k z hg]
  have hmul : lam * (Real.toNNReal lam⁻¹ : ℝ) = 1 := by
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hlam.le), mul_inv_cancel₀ hlam.ne']
  simp_rw [hmul, one_mul]

private def offDiagPerm {k : ℕ} (σ : Equiv.Perm (Fin k))
    (e : {e : Fin k × Fin k // e.1 < e.2}) : {e : Fin k × Fin k // e.1 < e.2} :=
  if h : σ e.1.1 < σ e.1.2 then ⟨(σ e.1.1, σ e.1.2), h⟩
  else ⟨(σ e.1.2, σ e.1.1), lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne e.2.ne).symm⟩

private lemma offDiagPerm_symm {k : ℕ} (σ : Equiv.Perm (Fin k))
    (e : {e : Fin k × Fin k // e.1 < e.2}) : offDiagPerm σ.symm (offDiagPerm σ e) = e := by
  unfold offDiagPerm; by_cases h₁ : σ e.1.1 < σ e.1.2
  · simp only [h₁, ↓reduceDIte, Equiv.symm_apply_apply, e.2]
  · simp only [h₁, ↓reduceDIte, Equiv.symm_apply_apply, not_lt_of_gt e.2]

private def offDiagPermEquiv {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    {e : Fin k × Fin k // e.1 < e.2} ≃ {e : Fin k × Fin k // e.1 < e.2} :=
  ⟨offDiagPerm σ, offDiagPerm σ.symm, offDiagPerm_symm σ, fun e ↦ by
    simpa using offDiagPerm_symm σ.symm e⟩

/-- Permutation invariance of `condConnectivityLaw` for symmetric connection probabilities `p`. -/
theorem condConnectivityLaw_perm (lam : ℝ) {p : Z → Z → ℝ} (hp_symm : ∀ x y, p x y = p y x)
    (k : ℕ) {z₁ z₂ : ℕ → Z} (σ : Equiv.Perm (Fin k)) (hz : ∀ i : Fin k, z₁ i = z₂ (σ i)) :
    condConnectivityLaw lam p k z₁ = condConnectivityLaw lam p k z₂ := by
  let τ := offDiagPermEquiv σ
  let E : ({e : Fin k × Fin k // e.1 < e.2} → Bool) ≃
      ({e : Fin k × Fin k // e.1 < e.2} → Bool) :=
    ⟨fun A e ↦ A (τ.symm e), fun A e ↦ A (τ e),
      fun A ↦ by funext e; simp [τ], fun A ↦ by funext e; simp [τ]⟩
  rw [condConnectivityLaw_def, condConnectivityLaw_def, ← E.symm.sum_comp]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hw : edgeGraphWeight p k z₁ (E.symm A) = edgeGraphWeight p k z₂ A := by
    rw [edgeGraphWeight_def, edgeGraphWeight_def]; conv_rhs => rw [← τ.prod_comp]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    change (if A (τ e) then clamp01 (p (z₁ e.1.1) (z₁ e.1.2))
      else 1 - clamp01 (p (z₁ e.1.1) (z₁ e.1.2))) = _
    have hτ : τ e = offDiagPerm σ e := rfl
    have hpair : p (z₁ e.1.1) (z₁ e.1.2) = p (z₂ (τ e).1.1) (z₂ (τ e).1.2) := by
      rw [hτ]; unfold offDiagPerm; by_cases hlt : σ e.1.1 < σ e.1.2
      · simp only [hlt, ↓reduceDIte, hz e.1.1, hz e.1.2]
      · simp only [hlt, ↓reduceDIte, hz e.1.1, hz e.1.2, hp_symm (z₂ (σ e.1.1)) (z₂ (σ e.1.2))]
    rw [hpair]
  have hm : connFiniteMeasureOfEdges lam k z₁ (E.symm A) = connFiniteMeasureOfEdges lam k z₂ A := by
    rw [connFiniteMeasureOfEdges, connFiniteMeasureOfEdges]; congr 1
    conv_rhs => rw [← τ.sum_comp]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    change (if A (τ e) then
      diracFiniteMeasure (z₁ e.1.1, z₁ e.1.2) + diracFiniteMeasure (z₁ e.1.2, z₁ e.1.1)
      else 0) = _
    have hτ : τ e = offDiagPerm σ e := rfl
    have hedge : diracFiniteMeasure (z₁ e.1.1, z₁ e.1.2) +
        diracFiniteMeasure (z₁ e.1.2, z₁ e.1.1) =
        diracFiniteMeasure (z₂ (τ e).1.1, z₂ (τ e).1.2) +
          diracFiniteMeasure (z₂ (τ e).1.2, z₂ (τ e).1.1) := by
      rw [hτ]; unfold offDiagPerm; by_cases hlt : σ e.1.1 < σ e.1.2
      · simp only [hlt, ↓reduceDIte, hz e.1.1, hz e.1.2]
      · simp only [hlt, ↓reduceDIte, hz e.1.1, hz e.1.2, add_comm]
    rw [hedge]
  rw [hw, hm]

private lemma measurable_connFiniteMeasureOfEdges (lam : ℝ) (k : ℕ)
    (A : {e : Fin k × Fin k // e.1 < e.2} → Bool) :
    Measurable (fun z : ℕ → Z ↦ connFiniteMeasureOfEdges lam k z A) := by
  refine measurable_finiteMeasure_of_toMeasure ?_
  simp_rw [connFiniteMeasureOfEdges_toMeasure]
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  simp_rw [smul_apply, smul_eq_mul, finset_sum_measure_apply]
  refine measurable_const.mul (Finset.measurable_sum _ fun e _ ↦ ?_)
  split_ifs
  · simp_rw [add_apply]
    exact ((Measure.measurable_coe hS).comp (Measure.measurable_dirac.comp
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))).add
      ((Measure.measurable_coe hS).comp (Measure.measurable_dirac.comp
        ((measurable_pi_apply _).prodMk (measurable_pi_apply _))))
  · exact measurable_const

/-- Joint measurability of `(k, z) ↦ condConnectivityLaw lam p k z`. -/
theorem measurable_condConnectivityLaw (lam : ℝ) {p : Z → Z → ℝ}
    (hp : Measurable (Function.uncurry p)) :
    Measurable (fun cfg : ℕ × (ℕ → Z) ↦ condConnectivityLaw lam p cfg.1 cfg.2) := by
  refine measurable_of_nat_fst fun k ↦ Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  simp_rw [condConnectivityLaw_def, finset_sum_measure_apply, smul_apply, smul_eq_mul]
  refine Finset.measurable_sum _ fun A _ ↦ ?_
  have hw : Measurable (fun z : ℕ → Z ↦ ENNReal.ofReal (edgeGraphWeight p k z A)) := by
    refine ENNReal.measurable_ofReal.comp ?_; simp_rw [edgeGraphWeight_def]
    refine Finset.measurable_prod _ fun e _ ↦ ?_
    have hpe : Measurable (fun z : ℕ → Z ↦ p (z e.1.1) (z e.1.2)) := by
      change Measurable (Function.uncurry p ∘ fun z : ℕ → Z ↦ (z e.1.1, z e.1.2))
      exact hp.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    split_ifs
    · exact measurable_clamp01.comp hpe
    · exact measurable_const.sub (measurable_clamp01.comp hpe)
  exact hw.mul ((Measure.measurable_coe hS).comp
    (Measure.measurable_dirac.comp (measurable_connFiniteMeasureOfEdges lam k A)))

/-- Markov kernel generating $L_2^o$ given `(k, z) : ℕ × (ℕ → Z)`. -/
def condConnectivityKernel (lam : ℝ) {p : Z → Z → ℝ} (hp : Measurable (Function.uncurry p)) :
    Kernel (ℕ × (ℕ → Z)) (FiniteMeasure (Z × Z)) :=
  ⟨fun cfg ↦ condConnectivityLaw lam p cfg.1 cfg.2, measurable_condConnectivityLaw lam hp⟩

/-- Evaluation of `condConnectivityKernel` on a configuration `cfg`. -/
@[simp, grind =]
theorem condConnectivityKernel_apply (lam : ℝ) {p : Z → Z → ℝ}
    (hp : Measurable (Function.uncurry p)) (cfg : ℕ × (ℕ → Z)) :
    condConnectivityKernel lam hp cfg = condConnectivityLaw lam p cfg.1 cfg.2 := by rfl

/-- `condConnectivityKernel` is a Markov kernel. -/
instance instIsMarkovKernelCondConnectivityKernel (lam : ℝ) {p : Z → Z → ℝ}
    (hp : Measurable (Function.uncurry p)) : IsMarkovKernel (condConnectivityKernel lam hp) :=
  ⟨fun cfg ↦ by rw [condConnectivityKernel_apply]; infer_instance⟩

/-- Permutation invariance of `condConnectivityKernel`. -/
theorem condConnectivityKernel_perm (lam : ℝ) {p : Z → Z → ℝ}
    (hp : Measurable (Function.uncurry p)) (hp_symm : ∀ x y, p x y = p y x) (k : ℕ)
    {z₁ z₂ : ℕ → Z} (σ : Equiv.Perm (Fin k)) (hz : ∀ i : Fin k, z₁ i = z₂ (σ i)) :
    condConnectivityKernel lam hp (k, z₁) = condConnectivityKernel lam hp (k, z₂) := by
  simp only [condConnectivityKernel_apply]; exact condConnectivityLaw_perm lam hp_symm k σ hz

/-- Latent marked Poisson configuration sample law on `ℕ × (ℕ → Z)`. -/
def poissonConfigSampleLaw (r : ℝ≥0) (Q : Measure Z) : Measure (ℕ × (ℕ → Z)) :=
  (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q)

/-- `poissonConfigSampleLaw r Q` is a probability measure when `Q` is a probability measure. -/
instance instIsProbabilityMeasurePoissonConfigSampleLaw (r : ℝ≥0) (Q : Measure Z)
    [IsProbabilityMeasure Q] : IsProbabilityMeasure (poissonConfigSampleLaw r Q) := by
  rw [poissonConfigSampleLaw]; infer_instance

/-- Joint law of `(L₁ᵒ, L₂ᵒ)` on `FiniteMeasure Z × FiniteMeasure (Z × Z)` from `(r, Q)`. -/
def jointBooleanSampleLaw (lam : ℝ) (r : ℝ≥0) (Q : Measure Z)
    {p : Z → Z → ℝ} (hp : Measurable (Function.uncurry p)) :
    Measure (FiniteMeasure Z × FiniteMeasure (Z × Z)) :=
  ((poissonConfigSampleLaw r Q) ⊗ₘ condConnectivityKernel lam hp).map
    (Prod.map (fun cfg : ℕ × (ℕ → Z) ↦ empiricalMarkFiniteMeasure lam cfg.1 cfg.2) id)

/-- Definitional expansion of `jointBooleanSampleLaw`. -/
theorem jointBooleanSampleLaw_def (lam : ℝ) (r : ℝ≥0) (Q : Measure Z)
    {p : Z → Z → ℝ} (hp : Measurable (Function.uncurry p)) :
    jointBooleanSampleLaw lam r Q hp =
      ((poissonConfigSampleLaw r Q) ⊗ₘ condConnectivityKernel lam hp).map
        (Prod.map (fun cfg : ℕ × (ℕ → Z) ↦ empiricalMarkFiniteMeasure lam cfg.1 cfg.2) id) := by
  rfl

/-- `jointBooleanSampleLaw` is a probability measure when `Q` is a probability measure. -/
instance instIsProbabilityMeasureJointBooleanSampleLaw (lam : ℝ) (r : ℝ≥0) (Q : Measure Z)
    [IsProbabilityMeasure Q] {p : Z → Z → ℝ} (hp : Measurable (Function.uncurry p)) :
    IsProbabilityMeasure (jointBooleanSampleLaw lam r Q hp) :=
  ⟨by rw [jointBooleanSampleLaw_def, Measure.map_apply
    ((measurable_empiricalMarkFiniteMeasure lam).prodMap measurable_id) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- First marginal of `jointBooleanSampleLaw` equals the scaled Poisson empirical mark law. -/
theorem fst_jointBooleanSampleLaw (lam : ℝ) (r : ℝ≥0) (Q : Measure Z) [IsProbabilityMeasure Q]
    {p : Z → Z → ℝ} (hp : Measurable (Function.uncurry p)) :
    (jointBooleanSampleLaw lam r Q hp).fst = (poissonConfigSampleLaw r Q).map
      (fun cfg : ℕ × (ℕ → Z) ↦ empiricalMarkFiniteMeasure lam cfg.1 cfg.2) := by
  let f : ℕ × (ℕ → Z) → FiniteMeasure Z := fun cfg ↦ empiricalMarkFiniteMeasure lam cfg.1 cfg.2
  have hm : Measurable (Prod.map f (@id (FiniteMeasure (Z × Z)))) :=
    (measurable_empiricalMarkFiniteMeasure lam).prodMap measurable_id
  rw [Measure.fst, jointBooleanSampleLaw_def, Measure.map_map measurable_fst hm]
  have hcomp : (@Prod.fst (FiniteMeasure Z) (FiniteMeasure (Z × Z))) ∘
      Prod.map f (@id (FiniteMeasure (Z × Z))) =
      f ∘ (@Prod.fst (ℕ × (ℕ → Z)) (FiniteMeasure (Z × Z))) := rfl
  rw [hcomp, ← Measure.map_map (measurable_empiricalMarkFiniteMeasure lam) measurable_fst,
    ← Measure.fst, Measure.fst_compProd]

private lemma nonempty_of_finiteMeasure_ne_zero {Λ : FiniteMeasure Z} (hΛ : Λ ≠ 0) :
    Nonempty Z := by
  by_contra hempty; have _ : IsEmpty Z := not_nonempty_iff.mp hempty
  refine hΛ (FiniteMeasure.eq_of_forall_toMeasure_apply_eq _ _ fun s _ ↦ ?_)
  rw [Set.eq_empty_of_isEmpty s]; simp

/-- Joint Boolean network law of `(L₁ᵒ, L₂ᵒ)` parameterized by intensity `Λ : FiniteMeasure Z`. -/
def jointBooleanNetworkLaw (lam : ℝ) (Λ : FiniteMeasure Z)
    {p : Z → Z → ℝ} (hp : Measurable (Function.uncurry p)) :
    Measure (FiniteMeasure Z × FiniteMeasure (Z × Z)) :=
  let _ := Classical.propDecidable (Λ = 0)
  if hΛ : Λ = 0 then Measure.dirac (0, 0)
  else
    have _ : Nonempty Z := nonempty_of_finiteMeasure_ne_zero hΛ
    jointBooleanSampleLaw lam Λ.mass (Λ.normalize : Measure Z) hp

/-- `jointBooleanNetworkLaw` is always a probability measure. -/
instance instIsProbabilityMeasureJointBooleanNetworkLaw (lam : ℝ) (Λ : FiniteMeasure Z)
    {p : Z → Z → ℝ} (hp : Measurable (Function.uncurry p)) :
    IsProbabilityMeasure (jointBooleanNetworkLaw lam Λ hp) := by
  classical
  rw [jointBooleanNetworkLaw]; split_ifs with hΛ
  · infer_instance
  · have _ : Nonempty Z := nonempty_of_finiteMeasure_ne_zero hΛ
    infer_instance

end ConditionalKernelAndJointLaw

/-! ### 4. Connection probability, Poisson void realization, and uniform critical scaling -/

section ConnectionProbability

variable {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}

/-- Connection probability $p_\lambda(b_1, b_2) = 1 - \exp(-\mu_\lambda(b_1 - b_2) Q_\lambda(b_1)
Q_\lambda(b_2))$. -/
def connectionProb (muLam : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (qLam : CoverageBall D → ℝ≥0∞) (b₁ b₂ : CoverageBall D) : ℝ :=
  1 - Real.exp (-(muLam (b₁.toSet - b₂.toSet)).toReal * (qLam b₁).toReal * (qLam b₂).toReal)

/-- Definitional unfolding of `connectionProb`. -/
theorem connectionProb_def (muLam : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (qLam : CoverageBall D → ℝ≥0∞) (b₁ b₂ : CoverageBall D) :
    connectionProb muLam qLam b₁ b₂ = 1 - Real.exp (-(muLam (b₁.toSet - b₂.toSet)).toReal *
      (qLam b₁).toReal * (qLam b₂).toReal) := by rfl

/-- Limiting connection kernel $\Psi(b_1, b_2) = \mu(b_1 - b_2) Q(b_1) Q(b_2)$. -/
def asymptoticConnectionKernel (mu : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (q : CoverageBall D → ℝ≥0∞) (b₁ b₂ : CoverageBall D) : ℝ :=
  (mu (b₁.toSet - b₂.toSet)).toReal * (q b₁).toReal * (q b₂).toReal

/-- Definitional unfolding of `asymptoticConnectionKernel`. -/
theorem asymptoticConnectionKernel_def (mu : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (q : CoverageBall D → ℝ≥0∞) (b₁ b₂ : CoverageBall D) :
    asymptoticConnectionKernel mu q b₁ b₂ =
      (mu (b₁.toSet - b₂.toSet)).toReal * (q b₁).toReal * (q b₂).toReal := by rfl

/-- `connectionProb` is nonnegative. -/
theorem connectionProb_nonneg (muLam : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (qLam : CoverageBall D → ℝ≥0∞) (b₁ b₂ : CoverageBall D) :
    0 ≤ connectionProb muLam qLam b₁ b₂ := by
  rw [connectionProb_def, sub_nonneg, Real.exp_le_one_iff]
  have hp : 0 ≤ (muLam (b₁.toSet - b₂.toSet)).toReal * (qLam b₁).toReal * (qLam b₂).toReal :=
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  linarith

/-- `connectionProb` is bounded above by `1`. -/
theorem connectionProb_le_one (muLam : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (qLam : CoverageBall D → ℝ≥0∞) (b₁ b₂ : CoverageBall D) :
    connectionProb muLam qLam b₁ b₂ ≤ 1 := by
  rw [connectionProb_def]
  linarith [Real.exp_pos (-(muLam (b₁.toSet - b₂.toSet)).toReal *
    (qLam b₁).toReal * (qLam b₂).toReal)]

/-- `asymptoticConnectionKernel` is nonnegative. -/
theorem asymptoticConnectionKernel_nonneg (mu : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (q : CoverageBall D → ℝ≥0∞) (b₁ b₂ : CoverageBall D) :
    0 ≤ asymptoticConnectionKernel mu q b₁ b₂ := by rw [asymptoticConnectionKernel_def]; positivity

/-- Symmetry of `connectionProb` when $\mu_\lambda(-S) = \mu_\lambda(S)$. -/
theorem connectionProb_comm {muLam : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hsym : ∀ S : Set (EuclideanSpace ℝ (Fin d)), muLam (-S) = muLam S)
    (qLam : CoverageBall D → ℝ≥0∞) (b₁ b₂ : CoverageBall D) :
    connectionProb muLam qLam b₁ b₂ = connectionProb muLam qLam b₂ b₁ := by
  rw [connectionProb_def, connectionProb_def]
  have hneg : b₂.toSet - b₁.toSet = -(b₁.toSet - b₂.toSet) := by rw [neg_sub]
  rw [hneg, hsym]; ring_nf

/-- **Poisson void-probability realization**: `connectionProb muLam qLam b₁ b₂` equals
$\mathbb{P}(N > 0)$ for $N \sim \mathrm{Po}(\mu_\lambda(b_1 - b_2) Q_\lambda(b_1) Q_\lambda(b_2))$.
-/
theorem poissonMeasure_pos_eq_connectionProb (muLam : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (qLam : CoverageBall D → ℝ≥0∞) (b₁ b₂ : CoverageBall D) :
    (poissonMeasure (Real.toNNReal
      ((muLam (b₁.toSet - b₂.toSet)).toReal * (qLam b₁).toReal * (qLam b₂).toReal))).real
        {n : ℕ | 0 < n} = connectionProb muLam qLam b₁ b₂ := by
  set u := (muLam (b₁.toSet - b₂.toSet)).toReal * (qLam b₁).toReal * (qLam b₂).toReal
  have hu : 0 ≤ u :=
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hcompl : {n : ℕ | 0 < n} = ({0} : Set ℕ)ᶜ := by ext n; simp [Nat.pos_iff_ne_zero]
  rw [hcompl, measureReal_compl (MeasurableSet.singleton 0), probReal_univ,
    poissonMeasure_real_singleton]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, Real.coe_toNNReal u hu]
  rw [connectionProb_def]; dsimp only [u]; ring_nf

private lemma lowerSemicontinuous_measure_ball {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (μ : Measure E) : LowerSemicontinuous (fun p : E × ℝ ↦ μ (Metric.ball p.1 p.2)) := by
  intro ⟨x, r⟩ y hy; dsimp only at hy
  have hiUnion : Metric.ball x r = ⋃ n : ℕ, Metric.ball x (r - 1 / ((n : ℝ) + 1)) := by
    ext z; simp only [Metric.mem_ball, Set.mem_iUnion]; refine ⟨fun hz ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz); exact ⟨n, by linarith⟩
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hmono : Monotone (fun n : ℕ ↦ Metric.ball x (r - 1 / ((n : ℝ) + 1))) := fun m n hmn ↦
    Metric.ball_subset_ball <| by
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      linarith [one_div_le_one_div_of_le hm1 hle]
  have htend : Tendsto (fun n : ℕ ↦ μ (Metric.ball x (r - 1 / ((n : ℝ) + 1))))
      atTop (𝓝 (μ (Metric.ball x r))) := hiUnion ▸ tendsto_measure_iUnion_atTop hmono
  obtain ⟨n, hn⟩ := (htend.eventually (isOpen_Ioi.mem_nhds hy)).exists
  let δ : ℝ := 1 / (2 * ((n : ℝ) + 1)); have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (x, r) hδ) fun ⟨x', r'⟩ hball ↦ ?_
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hball
  have hr2 := hball.2; rw [Real.dist_eq] at hr2
  have h2δ : 1 / ((n : ℝ) + 1) = 2 * δ := by
    dsimp only [δ]; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
  refine lt_of_lt_of_le hn (measure_mono fun z hz ↦ ?_); rw [Metric.mem_ball] at hz ⊢
  calc dist z x' ≤ dist z x + dist x' x := by rw [dist_comm x' x]; exact dist_triangle _ _ _
    _ < (r - 2 * δ) + δ := add_lt_add (by linarith) hball.1
    _ < r' := by linarith [(abs_lt.mp hr2).1]

/-- Joint Borel measurability of `connectionProb` when `μ` is a Borel measure and `qLam` is
measurable. -/
theorem measurable_connectionProb (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {qLam : CoverageBall D → ℝ≥0∞} (hq : Measurable qLam) :
    Measurable (fun p : CoverageBall D × CoverageBall D ↦
      connectionProb (fun S ↦ μ S) qLam p.1 p.2) := by
  simp_rw [connectionProb_def]
  have hball_meas : Measurable (fun p : CoverageBall D × CoverageBall D ↦
      μ (p.1.toSet - p.2.toSet)) := by
    have heq : (fun p : CoverageBall D × CoverageBall D ↦ μ (p.1.toSet - p.2.toSet)) =
        (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ μ (Metric.ball q.1 q.2)) ∘
          fun p : CoverageBall D × CoverageBall D ↦
            (p.1.center - p.2.center, p.1.radius + p.2.radius) := by
      ext p; simp [CoverageBall.toSet_sub_toSet]
    rw [heq]
    exact (lowerSemicontinuous_measure_ball μ).measurable.comp
      (((CoverageBall.continuous_center.comp continuous_fst).sub
        (CoverageBall.continuous_center.comp continuous_snd)).prodMk
        ((CoverageBall.continuous_radius.comp continuous_fst).add
          (CoverageBall.continuous_radius.comp continuous_snd))).measurable
  exact measurable_const.sub (Real.continuous_exp.measurable.comp
    ((((ENNReal.measurable_toReal.comp hball_meas).neg.mul
      (ENNReal.measurable_toReal.comp (hq.comp measurable_fst))).mul
        (ENNReal.measurable_toReal.comp (hq.comp measurable_snd)))))

private lemma sub_one_sub_exp_neg_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u - (1 - Real.exp (-u)) ∧ u - (1 - Real.exp (-u)) ≤ u ^ 2 / 2 := by
  refine ⟨by linarith [Real.add_one_le_exp (-u)], ?_⟩
  let f : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hd : ∀ t : ℝ, HasDerivAt f (-1 + t - -Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    exact (h1.add h2).sub h3
  have hmono : Monotone f := monotone_of_deriv_nonneg (fun t ↦ (hd t).differentiableAt)
    (fun t ↦ by rw [(hd t).deriv]; linarith [Real.add_one_le_exp (-t)])
  have h0 : f 0 ≤ f u := hmono hu; dsimp only [f] at h0; norm_num at h0; linarith

private lemma abs_mul_connectionProb_sub_mul_le {lam : ℝ} (hlam : 0 < lam)
    (muLam : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) (qLam : CoverageBall D → ℝ≥0∞)
    (b₁ b₂ : CoverageBall D) :
    |lam * connectionProb muLam qLam b₁ b₂ -
      lam * ((muLam (b₁.toSet - b₂.toSet)).toReal * (qLam b₁).toReal * (qLam b₂).toReal)| ≤
      (lam * ((muLam (b₁.toSet - b₂.toSet)).toReal * (qLam b₁).toReal * (qLam b₂).toReal)) ^ 2 /
        (2 * lam) := by
  set u := (muLam (b₁.toSet - b₂.toSet)).toReal * (qLam b₁).toReal * (qLam b₂).toReal
  have hu : 0 ≤ u :=
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  obtain ⟨hlo, hhi⟩ := sub_one_sub_exp_neg_bounds hu
  have hconn : connectionProb muLam qLam b₁ b₂ = 1 - Real.exp (-u) := by
    rw [connectionProb_def]; dsimp only [u]; ring_nf
  rw [hconn, abs_sub_comm, abs_of_nonneg (by nlinarith)]
  calc lam * u - lam * (1 - Real.exp (-u)) = lam * (u - (1 - Real.exp (-u))) := by ring
    _ ≤ lam * (u ^ 2 / 2) := mul_le_mul_of_nonneg_left hhi hlam.le
    _ = (lam * u) ^ 2 / (2 * lam) := by field_simp [hlam.ne']

/-- **Proposition (Probability of connection, Section 2.1)**: under critical scaling
$\lambda^{-3} \mu_\lambda(b_1 - b_2) \to \mu(b_1 - b_2)$, $\lambda^2 Q_\lambda(b_1) \to Q(b_1)$,
and $\lambda^2 Q_\lambda(b_2) \to Q(b_2)$, $\lambda p_\lambda(b_1, b_2) \to \Psi(b_1, b_2)$. -/
theorem tendsto_mul_connectionProb {muLam : ℝ → Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    {qLam : ℝ → CoverageBall D → ℝ≥0∞} {mu : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    {q : CoverageBall D → ℝ≥0∞} {b₁ b₂ : CoverageBall D}
    (hmu : Tendsto (fun lam ↦ lam ^ (-3 : ℝ) * (muLam lam (b₁.toSet - b₂.toSet)).toReal)
      atTop (𝓝 (mu (b₁.toSet - b₂.toSet)).toReal))
    (hq₁ : Tendsto (fun lam ↦ lam ^ (2 : ℝ) * (qLam lam b₁).toReal) atTop (𝓝 (q b₁).toReal))
    (hq₂ : Tendsto (fun lam ↦ lam ^ (2 : ℝ) * (qLam lam b₂).toReal) atTop (𝓝 (q b₂).toReal)) :
    Tendsto (fun lam ↦ lam * connectionProb (muLam lam) (qLam lam) b₁ b₂)
      atTop (𝓝 (asymptoticConnectionKernel mu q b₁ b₂)) := by
  let u : ℝ → ℝ := fun lam ↦
    (muLam lam (b₁.toSet - b₂.toSet)).toReal * (qLam lam b₁).toReal * (qLam lam b₂).toReal
  have hlu : Tendsto (fun lam ↦ lam * u lam) atTop
      (𝓝 (asymptoticConnectionKernel mu q b₁ b₂)) := by
    rw [asymptoticConnectionKernel_def]; refine ((hmu.mul hq₁).mul hq₂).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hpow : lam ^ (-3 : ℝ) * lam ^ (2 : ℝ) * lam ^ (2 : ℝ) = lam := by
      rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]; norm_num
    dsimp only [u]; linear_combination u lam * hpow
  have hub : Tendsto (fun lam ↦ (lam * u lam) ^ 2 / (2 * lam)) atTop (𝓝 0) := by
    have h0 := ((hlu.pow 2).div_atTop tendsto_id).div_const 2; rw [zero_div] at h0
    exact h0.congr fun lam ↦ by simp [div_div, mul_comm]
  have herr : Tendsto (fun lam ↦ lam * connectionProb (muLam lam) (qLam lam) b₁ b₂ - lam * u lam)
      atTop (𝓝 0) := squeeze_zero_norm' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    simpa [Real.norm_eq_abs, u] using
      abs_mul_connectionProb_sub_mul_le hlam (muLam lam) (qLam lam) b₁ b₂) hub
  simpa using herr.add hlu

/-- Quantitative $O(1/\lambda)$ bound under proportional scaling $\mu_\lambda = \lambda^3 \mu$
and $Q_\lambda = \lambda^{-2} Q$. -/
theorem abs_mul_connectionProb_sub_le {muLam : ℝ → Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    {qLam : ℝ → CoverageBall D → ℝ≥0∞} {mu : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    {q : CoverageBall D → ℝ≥0∞} {lam B : ℝ} (hlam : 0 < lam) {b₁ b₂ : CoverageBall D}
    (hmu : (muLam lam (b₁.toSet - b₂.toSet)).toReal =
      lam ^ (3 : ℝ) * (mu (b₁.toSet - b₂.toSet)).toReal)
    (hq₁ : (qLam lam b₁).toReal = lam ^ (-2 : ℝ) * (q b₁).toReal)
    (hq₂ : (qLam lam b₂).toReal = lam ^ (-2 : ℝ) * (q b₂).toReal)
    (hB : asymptoticConnectionKernel mu q b₁ b₂ ≤ B) :
    |lam * connectionProb (muLam lam) (qLam lam) b₁ b₂ -
      asymptoticConnectionKernel mu q b₁ b₂| ≤ B ^ 2 / (2 * lam) := by
  have hlu : lam * ((muLam lam (b₁.toSet - b₂.toSet)).toReal *
      (qLam lam b₁).toReal * (qLam lam b₂).toReal) = asymptoticConnectionKernel mu q b₁ b₂ := by
    rw [hmu, hq₁, hq₂, asymptoticConnectionKernel_def]
    have hpow : lam ^ (3 : ℝ) * lam ^ (-2 : ℝ) * lam ^ (-2 : ℝ) = lam⁻¹ := by
      rw [← Real.rpow_add hlam, ← Real.rpow_add hlam]; norm_num; exact Real.rpow_neg_one lam
    calc lam * ((lam ^ (3 : ℝ) * (mu (b₁.toSet - b₂.toSet)).toReal) *
          (lam ^ (-2 : ℝ) * (q b₁).toReal) * (lam ^ (-2 : ℝ) * (q b₂).toReal))
        = lam * (lam ^ (3 : ℝ) * lam ^ (-2 : ℝ) * lam ^ (-2 : ℝ)) *
            ((mu (b₁.toSet - b₂.toSet)).toReal * (q b₁).toReal * (q b₂).toReal) := by ring
      _ = _ := by rw [hpow, mul_inv_cancel₀ hlam.ne', one_mul]
  have hbd := abs_mul_connectionProb_sub_mul_le hlam (muLam lam) (qLam lam) b₁ b₂
  rw [hlu] at hbd
  exact hbd.trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (asymptoticConnectionKernel_nonneg mu q b₁ b₂) hB 2) (by positivity))

private lemma tendstoUniformly_mul_of_bdd {X : Type*} {F G : ℝ → X → ℝ} {f g : X → ℝ}
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hf_bdd : ∀ x, |f x| ≤ A) (hg_bdd : ∀ x, |g x| ≤ B)
    (hF : TendstoUniformly F f atTop) (hG : TendstoUniformly G g atTop) :
    TendstoUniformly (fun lam x ↦ F lam x * G lam x) (fun x ↦ f x * g x) atTop := by
  rw [Metric.tendstoUniformly_iff] at hF hG ⊢; intro ε hε
  let C : ℝ := A + B + 2; have hC : 0 < C := by dsimp only [C]; positivity
  let δ : ℝ := min 1 (ε / C); have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hC)
  filter_upwards [hF δ hδ, hG δ hδ] with lam hFl hGl x
  have hFx : |F lam x - f x| < δ := by have h := hFl x; rwa [Real.dist_eq, abs_sub_comm] at h
  have hGx : |G lam x - g x| < δ := by have h := hGl x; rwa [Real.dist_eq, abs_sub_comm] at h
  have hG_le : |G lam x| ≤ B + 1 := by
    linarith [abs_sub_abs_le_abs_sub (G lam x) (g x), hf_bdd x, hg_bdd x, min_le_left 1 (ε / C)]
  rw [Real.dist_eq, abs_sub_comm]
  have hdecomp : F lam x * G lam x - f x * g x =
      (F lam x - f x) * G lam x + f x * (G lam x - g x) := by ring
  calc |F lam x * G lam x - f x * g x|
      ≤ |F lam x - f x| * |G lam x| + |f x| * |G lam x - g x| := by
        rw [hdecomp]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ δ * (B + 1) + A * δ := add_le_add
        (mul_le_mul hFx.le hG_le (abs_nonneg _) hδ.le)
        (mul_le_mul (hf_bdd x) hGx.le (abs_nonneg _) hA.le)
    _ < δ * C := by dsimp only [C]; nlinarith
    _ ≤ ε := (mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le).trans_eq
        (div_mul_cancel₀ ε hC.ne')

/-- Uniform convergence $\lambda p_\lambda \to \Psi$ on `CoverageBall D × CoverageBall D` when
$\lambda^{-3} \mu_\lambda$ and $\lambda^2 Q_\lambda$ converge uniformly with bounded limits. -/
theorem tendstoUniformly_mul_connectionProb {muLam : ℝ → Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    {qLam : ℝ → CoverageBall D → ℝ≥0∞} {mu : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    {q : CoverageBall D → ℝ≥0∞}
    (hmu : TendstoUniformly (fun lam (p : CoverageBall D × CoverageBall D) ↦
      lam ^ (-3 : ℝ) * (muLam lam (p.1.toSet - p.2.toSet)).toReal)
      (fun p ↦ (mu (p.1.toSet - p.2.toSet)).toReal) atTop)
    (hq : TendstoUniformly (fun lam (b : CoverageBall D) ↦ lam ^ (2 : ℝ) * (qLam lam b).toReal)
      (fun b ↦ (q b).toReal) atTop)
    (hmu_bdd : ∃ M : ℝ, ∀ b₁ b₂ : CoverageBall D, (mu (b₁.toSet - b₂.toSet)).toReal ≤ M)
    (hq_bdd : ∃ K : ℝ, ∀ b : CoverageBall D, (q b).toReal ≤ K) :
    TendstoUniformly (fun lam (p : CoverageBall D × CoverageBall D) ↦
      lam * connectionProb (muLam lam) (qLam lam) p.1 p.2)
      (fun p ↦ asymptoticConnectionKernel mu q p.1 p.2) atTop := by
  obtain ⟨M₀, hM₀⟩ := hmu_bdd; obtain ⟨K₀, hK₀⟩ := hq_bdd
  let M : ℝ := max M₀ 1; let K : ℝ := max K₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM : ∀ b₁ b₂ : CoverageBall D, (mu (b₁.toSet - b₂.toSet)).toReal ≤ M :=
    fun b₁ b₂ ↦ (hM₀ b₁ b₂).trans (le_max_left _ _)
  have hK : ∀ b : CoverageBall D, (q b).toReal ≤ K := fun b ↦ (hK₀ b).trans (le_max_left _ _)
  have hq₁ : TendstoUniformly (fun lam (p : CoverageBall D × CoverageBall D) ↦
      lam ^ (2 : ℝ) * (qLam lam p.1).toReal) (fun p ↦ (q p.1).toReal) atTop := hq.comp Prod.fst
  have hq₂ : TendstoUniformly (fun lam (p : CoverageBall D × CoverageBall D) ↦
      lam ^ (2 : ℝ) * (qLam lam p.2).toReal) (fun p ↦ (q p.2).toReal) atTop := hq.comp Prod.snd
  have h12 := tendstoUniformly_mul_of_bdd hM_pos hK_pos
    (fun p ↦ by rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact hM p.1 p.2)
    (fun p ↦ by rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact hK p.1) hmu hq₁
  have h123 := tendstoUniformly_mul_of_bdd (mul_pos hM_pos hK_pos) hK_pos
    (fun p ↦ by
      rw [abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      exact mul_le_mul (hM p.1 p.2) (hK p.1) ENNReal.toReal_nonneg hM_pos.le)
    (fun p ↦ by rw [abs_of_nonneg ENNReal.toReal_nonneg]; exact hK p.2) h12 hq₂
  rw [Metric.tendstoUniformly_iff] at h123 ⊢; intro ε hε
  let B : ℝ := M * K ^ 2 + 1
  filter_upwards [eventually_gt_atTop (max 1 (B ^ 2 / ε)),
    h123 (min 1 (ε / 2)) (by positivity)] with lam hlam hprod_lam p
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlam.le)
  have hlam_gt : B ^ 2 / ε < lam := lt_of_le_of_lt (le_max_right _ _) hlam
  let u : ℝ :=
    (muLam lam (p.1.toSet - p.2.toSet)).toReal * (qLam lam p.1).toReal * (qLam lam p.2).toReal
  have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
  have hpow : lam ^ (-3 : ℝ) * lam ^ (2 : ℝ) * lam ^ (2 : ℝ) = lam := by
    rw [← Real.rpow_add hlam_pos, ← Real.rpow_add hlam_pos]; norm_num
  have herr1 : |asymptoticConnectionKernel mu q p.1 p.2 - lam * u| < min 1 (ε / 2) := by
    have hp := hprod_lam p; rw [Real.dist_eq] at hp
    have heq : (lam ^ (-3 : ℝ) * (muLam lam (p.1.toSet - p.2.toSet)).toReal) *
        (lam ^ (2 : ℝ) * (qLam lam p.1).toReal) * (lam ^ (2 : ℝ) * (qLam lam p.2).toReal) =
        lam * u := by dsimp only [u]; linear_combination u * hpow
    rwa [heq, ← asymptoticConnectionKernel_def] at hp
  have hpsi_le : asymptoticConnectionKernel mu q p.1 p.2 ≤ M * K ^ 2 := by
    rw [asymptoticConnectionKernel_def]
    calc (mu (p.1.toSet - p.2.toSet)).toReal * (q p.1).toReal * (q p.2).toReal
        ≤ M * K * K := mul_le_mul (mul_le_mul (hM p.1 p.2) (hK p.1)
            ENNReal.toReal_nonneg hM_pos.le) (hK p.2) ENNReal.toReal_nonneg (by positivity)
      _ = M * K ^ 2 := by ring
  have hlu_le : lam * u ≤ B := by
    have hlt1 := (abs_lt.mp (lt_of_lt_of_le herr1 (min_le_left _ _))).1; dsimp only [B]; linarith
  have htaylor : |lam * u - lam * connectionProb (muLam lam) (qLam lam) p.1 p.2| < ε / 2 := by
    rw [abs_sub_comm]
    calc |lam * connectionProb (muLam lam) (qLam lam) p.1 p.2 - lam * u|
        ≤ (lam * u) ^ 2 / (2 * lam) :=
          abs_mul_connectionProb_sub_mul_le hlam_pos (muLam lam) (qLam lam) p.1 p.2
      _ ≤ B ^ 2 / (2 * lam) := div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg hlam_pos.le hu_nn) hlu_le 2) (by positivity)
      _ < ε / 2 := by
          have hmul : B ^ 2 < lam * ε := (div_lt_iff₀ hε).mp hlam_gt
          rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
  rw [Real.dist_eq]
  exact (abs_sub_le _ (lam * u) _).trans_lt
    ((add_lt_add (lt_of_lt_of_le herr1 (min_le_right _ _)) htaylor).trans_eq (add_halves ε))

end ConnectionProbability

/-! ### 5. Conditional and joint symmetric rate functions and 3D specialization -/

section RateFunctions

variable {α : Type*} [MeasurableSpace α]

/-- Conditional large deviation rate function $I_\omega(\pi) = \frac{1}{2} D_{\mathrm{KL}}(\pi
\,\|\, \nu_\omega)$. -/
def conditionalRate (nuOmega pi : Measure α) : ℝ≥0∞ := 2⁻¹ * klDiv pi nuOmega

/-- Definitional unfolding of `conditionalRate`. -/
theorem conditionalRate_def (nuOmega pi : Measure α) :
    conditionalRate nuOmega pi = 2⁻¹ * klDiv pi nuOmega := by rfl

/-- `conditionalRate` vanishes at $\pi = \nu_\omega$ when $\nu_\omega$ is $\sigma$-finite. -/
@[simp]
theorem conditionalRate_self (nuOmega : Measure α) [SigmaFinite nuOmega] :
    conditionalRate nuOmega nuOmega = 0 := by simp [conditionalRate_def]

/-- For finite measures, `conditionalRate nuOmega pi = 0` iff `pi = nuOmega`. -/
theorem conditionalRate_eq_zero_iff (nuOmega pi : Measure α)
    [IsFiniteMeasure nuOmega] [IsFiniteMeasure pi] :
    conditionalRate nuOmega pi = 0 ↔ pi = nuOmega := by
  rw [conditionalRate_def, mul_eq_zero, klDiv_eq_zero_iff]; simp

/-- Joint large deviation rate function $I(\omega, \pi)$ for probability marks $\omega$. -/
def jointRate {β : Type*} [MeasurableSpace β] (refMark : Measure α)
    (refConn : Measure α → Measure β) (omega : Measure α) (pi : Measure β) : ℝ≥0∞ :=
  if omega Set.univ = 1 ∧ pi Set.univ < ∞ then
    klDiv omega refMark + conditionalRate (refConn omega) pi
  else ∞

/-- Definitional unfolding of `jointRate`. -/
theorem jointRate_def {β : Type*} [MeasurableSpace β] (refMark : Measure α)
    (refConn : Measure α → Measure β) (omega : Measure α) (pi : Measure β) :
    jointRate refMark refConn omega pi = if omega Set.univ = 1 ∧ pi Set.univ < ∞ then
      klDiv omega refMark + conditionalRate (refConn omega) pi else ∞ := by rfl

/-- Decomposition of `jointRate` when $\omega$ is a probability measure and $\pi$ is finite. -/
theorem jointRate_of_isProbabilityMeasure {β : Type*} [MeasurableSpace β] (refMark : Measure α)
    (refConn : Measure α → Measure β) (omega : Measure α) [IsProbabilityMeasure omega]
    (pi : Measure β) [IsFiniteMeasure pi] : jointRate refMark refConn omega pi =
      klDiv omega refMark + conditionalRate (refConn omega) pi := by
  rw [jointRate_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨measure_univ, measure_lt_top pi Set.univ⟩ h

/-- Swap symmetry predicate `(pi : Measure (α × α)).map Prod.swap = pi` on `FiniteMeasure`. -/
def IsSymmetricFiniteMeasure (pi : FiniteMeasure (α × α)) : Prop :=
  (pi : Measure (α × α)).map Prod.swap = (pi : Measure (α × α))

/-- Unfolding equivalence for `IsSymmetricFiniteMeasure`. -/
@[simp, grind =]
theorem isSymmetricFiniteMeasure_iff (pi : FiniteMeasure (α × α)) : IsSymmetricFiniteMeasure pi ↔
    (pi : Measure (α × α)).map Prod.swap = (pi : Measure (α × α)) := by rfl

/-- Equivalent `FiniteMeasure.map` characterization of `IsSymmetricFiniteMeasure`. -/
theorem isSymmetricFiniteMeasure_iff_map_swap (pi : FiniteMeasure (α × α)) :
    IsSymmetricFiniteMeasure pi ↔ pi.map Prod.swap = pi := by
  rw [isSymmetricFiniteMeasure_iff, ← FiniteMeasure.toMeasure_map,
    FiniteMeasure.toMeasure_injective.eq_iff]

/-- Symmetric finite pair measures form a weakly closed subset of `FiniteMeasure (α × α)`. -/
theorem isClosed_isSymmetricFiniteMeasure [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] [SecondCountableTopology α] [BorelSpace α] :
    IsClosed {pi : FiniteMeasure (α × α) | IsSymmetricFiniteMeasure pi} := by
  have heq : {pi : FiniteMeasure (α × α) | IsSymmetricFiniteMeasure pi} =
      {pi : FiniteMeasure (α × α) | pi.map Prod.swap = pi} := by
    ext pi; exact isSymmetricFiniteMeasure_iff_map_swap pi
  rw [heq]; exact isClosed_eq (FiniteMeasure.continuous_map continuous_swap) continuous_id

/-- Conditional rate function restricted to symmetric finite pair measures. -/
def conditionalSymmRate (nuOmega pi : FiniteMeasure (α × α)) : ℝ≥0∞ :=
  @ite _ (IsSymmetricFiniteMeasure pi) (Classical.propDecidable _)
    (conditionalRate (nuOmega : Measure (α × α)) (pi : Measure (α × α))) ∞

/-- Definitional expansion of `conditionalSymmRate`. -/
theorem conditionalSymmRate_def (nuOmega pi : FiniteMeasure (α × α)) :
    conditionalSymmRate nuOmega pi =
      @ite _ (IsSymmetricFiniteMeasure pi) (Classical.propDecidable _)
        (conditionalRate (nuOmega : Measure (α × α)) (pi : Measure (α × α))) ∞ := by rfl

/-- Evaluation of `conditionalSymmRate` on a symmetric finite measure. -/
theorem conditionalSymmRate_of_symm {nuOmega pi : FiniteMeasure (α × α)}
    (h : IsSymmetricFiniteMeasure pi) : conditionalSymmRate nuOmega pi =
      conditionalRate (nuOmega : Measure (α × α)) (pi : Measure (α × α)) := by
  rw [conditionalSymmRate_def]
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hnot ↦ absurd h hnot

/-- Evaluation of `conditionalSymmRate` on an asymmetric finite measure. -/
theorem conditionalSymmRate_of_not_symm {nuOmega pi : FiniteMeasure (α × α)}
    (h : ¬ IsSymmetricFiniteMeasure pi) : conditionalSymmRate nuOmega pi = ∞ := by
  rw [conditionalSymmRate_def]
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun hs ↦ absurd hs h

/-- Zero-locus characterization of `conditionalSymmRate`. -/
theorem conditionalSymmRate_eq_zero_iff {nuOmega pi : FiniteMeasure (α × α)} :
    conditionalSymmRate nuOmega pi = 0 ↔ IsSymmetricFiniteMeasure pi ∧ pi = nuOmega := by
  by_cases hs : IsSymmetricFiniteMeasure pi
  · rw [conditionalSymmRate_of_symm hs, conditionalRate_eq_zero_iff,
      FiniteMeasure.toMeasure_injective.eq_iff]
    exact ⟨fun h ↦ ⟨hs, h⟩, fun h ↦ h.2⟩
  · rw [conditionalSymmRate_of_not_symm hs]
    exact ⟨fun h ↦ absurd h ENNReal.top_ne_zero, fun h ↦ absurd h.1 hs⟩

/-- Joint symmetric rate function on `FiniteMeasure α × FiniteMeasure (α × α)`. -/
def jointSymmRate (refMark : FiniteMeasure α) (refConn : FiniteMeasure α → FiniteMeasure (α × α))
    (p : FiniteMeasure α × FiniteMeasure (α × α)) : ℝ≥0∞ :=
  klDiv (p.1 : Measure α) (refMark : Measure α) + conditionalSymmRate (refConn p.1) p.2

/-- Unapplied definitional expansion of `jointSymmRate`. -/
theorem jointSymmRate_def (refMark : FiniteMeasure α)
    (refConn : FiniteMeasure α → FiniteMeasure (α × α)) : jointSymmRate refMark refConn = fun p ↦
      klDiv (p.1 : Measure α) (refMark : Measure α) + conditionalSymmRate (refConn p.1) p.2 := by
  rfl

/-- Applied evaluation of `jointSymmRate`. -/
@[simp, grind =]
theorem jointSymmRate_apply (refMark : FiniteMeasure α)
    (refConn : FiniteMeasure α → FiniteMeasure (α × α))
    (p : FiniteMeasure α × FiniteMeasure (α × α)) : jointSymmRate refMark refConn p =
      klDiv (p.1 : Measure α) (refMark : Measure α) + conditionalSymmRate (refConn p.1) p.2 := by
  rfl

/-- Zero-locus characterization of `jointSymmRate`. -/
theorem jointSymmRate_eq_zero_iff {refMark : FiniteMeasure α}
    {refConn : FiniteMeasure α → FiniteMeasure (α × α)}
    {p : FiniteMeasure α × FiniteMeasure (α × α)} : jointSymmRate refMark refConn p = 0 ↔
      p.1 = refMark ∧ IsSymmetricFiniteMeasure p.2 ∧ p.2 = refConn refMark := by
  rw [jointSymmRate_apply, add_eq_zero, klDiv_eq_zero_iff,
    FiniteMeasure.toMeasure_injective.eq_iff, conditionalSymmRate_eq_zero_iff]
  exact ⟨fun ⟨h1, hs, h2⟩ ↦ by subst h1; exact ⟨rfl, hs, h2⟩,
    fun ⟨h1, hs, h2⟩ ↦ by subst h1; exact ⟨rfl, hs, h2⟩⟩

/-- **Corollary (`cor:main` scaling kernel, Section 2.2)**: homogeneous 3D ball-volume formula. -/
theorem homogeneousVolumeKernel_eq {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} (volD : ℝ)
    (hvolD : 0 < volD) (mu : Set (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (hmu : ∀ S : Set (EuclideanSpace ℝ (Fin d)), (mu S).toReal = (volume S).toReal)
    (q : CoverageBall D → ℝ≥0∞)
    (hq : ∀ b : CoverageBall D, (q b).toReal = 4 / 3 * Real.pi * b.radius ^ 3 / volD)
    (b₁ b₂ : CoverageBall D) : asymptoticConnectionKernel mu q b₁ b₂ =
      16 / 9 * Real.pi ^ 2 * b₁.radius ^ 3 * b₂.radius ^ 3 *
        ((volume (b₁.toSet - b₂.toSet)).toReal / volD ^ 2) := by
  rw [asymptoticConnectionKernel_def, hmu, hq b₁, hq b₂]; field_simp [hvolD.ne']; ring

end RateFunctions

/-! ### 6. Intended-domain non-vacuity and disjoint-ball void-probability witness -/

section NonVacuity

private def unitBallInTen (c : ℝ) (hc : |c| < 9) :
    CoverageBall (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10) :=
  ⟨EuclideanSpace.single 0 c, 1,
    by rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs]; linarith,
    zero_lt_one, fun y hy ↦ by
      rw [Metric.mem_ball] at hy ⊢
      have hnorm : dist (EuclideanSpace.single (0 : Fin 3) c) 0 = |c| := by
        rw [dist_zero_right, PiLp.norm_single, Real.norm_eq_abs]
      linarith [dist_triangle y (EuclideanSpace.single 0 c) 0]⟩

private lemma unitBallInTen_volume_sub (c₁ c₂ : ℝ) (h₁ : |c₁| < 9) (h₂ : |c₂| < 9) :
    (volume ((unitBallInTen c₁ h₁).toSet - (unitBallInTen c₂ h₂).toSet)).toReal =
      32 / 3 * Real.pi := by
  rw [(unitBallInTen c₁ h₁).volume_toSet_sub_toSet_fin_three (unitBallInTen c₂ h₂)]
  have hr : ((unitBallInTen c₁ h₁).radius + (unitBallInTen c₂ h₂).radius) ^ 3 = (8 : ℝ) := by
    norm_num [unitBallInTen]
  rw [hr, ENNReal.toReal_ofReal (by positivity)]; ring

/-- Concrete overlapping 3D witness in `Metric.ball 0 10` for `CoverageBall` and `connectionProb`.
-/
theorem exists_nontrivial_coverageBall_pair :
    ∃ (D : Set (EuclideanSpace ℝ (Fin 3))) (b₁ b₂ : CoverageBall D), b₁ ≠ b₂ ∧
      isConnectedBall b₁ b₂ ∧
      0 < connectionProb (fun S ↦ volume S) (fun b ↦ ENNReal.ofReal b.radius) b₁ b₂ := by
  let b₁ := unitBallInTen 0 (by norm_num); let b₂ := unitBallInTen 1 (by norm_num)
  refine ⟨Metric.ball 0 10, b₁, b₂, ?_, ?_, ?_⟩
  · intro h; have h0 := congrArg (fun b ↦ b.center 0) h; norm_num [b₁, b₂, unitBallInTen] at h0
  · rw [isConnectedBall_iff_dist_lt]
    have hd : dist b₁.center b₂.center = 1 := by simp [b₁, b₂, unitBallInTen, dist_zero_left]
    rw [hd]; norm_num [b₁, b₂, unitBallInTen]
  · rw [connectionProb_def, sub_pos, Real.exp_lt_one_iff, unitBallInTen_volume_sub]
    have hq : ∀ c (hc : |c| < 9), (ENNReal.ofReal (unitBallInTen c hc).radius).toReal = 1 :=
      fun _ _ ↦ by norm_num [unitBallInTen]
    rw [hq, hq]; nlinarith [Real.pi_pos]

/-- Concrete 3D counterexample in `Metric.ball 0 10` showing two disjoint coverage balls
(`¬ isConnectedBall b₁ b₂`) still satisfy `0 < connectionProb` under positive ball weights. -/
theorem disjoint_balls_connectionProb_pos_counterexample :
    ∃ (b₁ b₂ : CoverageBall (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 10)),
      ¬ isConnectedBall b₁ b₂ ∧ b₁.toSet ∩ b₂.toSet = ∅ ∧ 0 < connectionProb (fun S ↦ volume S)
        (fun b ↦ ENNReal.ofReal (min (1 / 2) b.radius)) b₁ b₂ := by
  let b₁ := unitBallInTen 0 (by norm_num); let b₂ := unitBallInTen 5 (by norm_num)
  have hnotconn : ¬ isConnectedBall b₁ b₂ := by
    rw [isConnectedBall_iff_dist_lt]
    have hd : dist b₁.center b₂.center = 5 := by simp [b₁, b₂, unitBallInTen, dist_zero_left]
    rw [hd]; norm_num [b₁, b₂, unitBallInTen]
  refine ⟨b₁, b₂, hnotconn, Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hnotconn ⟨z, hz⟩, ?_⟩
  rw [connectionProb_def, sub_pos, Real.exp_lt_one_iff, unitBallInTen_volume_sub]
  have hq : ∀ c (hc : |c| < 9),
      (ENNReal.ofReal (min (1 / 2 : ℝ) (unitBallInTen c hc).radius)).toReal = 1 / 2 :=
    fun _ _ ↦ by norm_num [unitBallInTen]
  rw [hq, hq]; nlinarith [Real.pi_pos]

end NonVacuity

end Papers.arxiv_2108_11820
