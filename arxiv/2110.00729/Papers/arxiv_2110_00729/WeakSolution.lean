module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mokhtar Kirane, Ahmad Z. Fino, Sebti
   Kerbal, "Nonexistence of global positive solutions for p-Laplacian equations with non-linear
   memory", arXiv:2110.00729, https://arxiv.org/abs/2110.00729. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ParabolicCapacity.Defs
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Space-Time Domains, Carathéodory Operators, and Weak Solutions

This module formalizes Section 3 (Definition 3.1) and Remark 1.3 from Kirane–Fino–Kerbal
(`arXiv:2110.00729v1`): space-time domains and localized cylinders, the $p$-Laplacian flux and
Carathéodory operator classes, Bochner/Sobolev space-time function spaces, and weak solution
formulations and lifespan.

## Main declarations

* Space-time domains (`Papers.arxiv_2110_00729`):
  `spaceTimeSlab`, `openBall2B`, `localizedCylinder`, `annulusB`.
* Flux operators: `pLaplacianFlux`, `IsCaratheodoryFlux`, `IsCoerciveBoundedFlux`,
  `IsFluxPowerCoercive`, `IsCoerciveBoundedFlux.isFluxPowerCoercive`.
* Space-time spaces & weak derivatives: `HasHalfSpaceWeakGrad`, `HasSlabWeakGrad`,
  `HasSlabWeakTimeDeriv`, `MemLocalSpaceTimeLp`, `MemLpTimeW1pLoc`, `MemW12TimeL2Loc`,
  `ContTimeL2Loc`, `HasCompactSlabSupport`, `IsAdmissibleTestFun`.
* Weak solutions: `IsCaratheodoryWeakSolutionOn`, `IsWeakSolutionOn`,
  `IsGlobalCaratheodoryWeakSolution`, `IsGlobalWeakSolution`, `weakLifespan`.

## Source correspondence

* `main.tex` (`arXiv:2110.00729v1`):
  Remark 1.3 (`\label{condition1}`, `\label{condition2}`), Section 3, Definition 3.1
  (`\label{definitionweak}`, `\label{weaksolution}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2110_00729

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal Topology

/-! ### 1. Space-Time Domains and Localized Cylinders -/

section Domains

/-- The open space-time slab $Q_T = (0, T) \times \mathbb{R}^d$. -/
def spaceTimeSlab (d : ℕ) (T : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  Set.Ioo 0 T ×ˢ Set.univ

theorem spaceTimeSlab_def (d : ℕ) (T : ℝ) :
    spaceTimeSlab d T = Set.Ioo 0 T ×ˢ Set.univ := rfl

@[simp, grind =]
theorem mem_spaceTimeSlab_iff {d : ℕ} {T : ℝ} {z : ℝ × EuclideanSpace ℝ (Fin d)} :
    z ∈ spaceTimeSlab d T ↔ 0 < z.1 ∧ z.1 < T := by
  simp [spaceTimeSlab]

theorem isOpen_spaceTimeSlab (d : ℕ) (T : ℝ) : IsOpen (spaceTimeSlab d T) :=
  isOpen_Ioo.prod isOpen_univ

theorem measurableSet_spaceTimeSlab (d : ℕ) (T : ℝ) : MeasurableSet (spaceTimeSlab d T) :=
  (isOpen_spaceTimeSlab d T).measurableSet

theorem spaceTimeSlab_mono {d : ℕ} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    spaceTimeSlab d T₁ ⊆ spaceTimeSlab d T₂ :=
  Set.prod_mono (Set.Ioo_subset_Ioo_right hT) Set.Subset.rfl

/-- The open ball $\Omega(B) = \{x \in \mathbb{R}^d : \|x\| < 2B\}$. -/
def openBall2B (d : ℕ) (B : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.ball 0 (2 * B)

theorem openBall2B_def (d : ℕ) (B : ℝ) :
    openBall2B d B = Metric.ball 0 (2 * B) := rfl

@[simp, grind =]
theorem mem_openBall2B_iff {d : ℕ} {B : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openBall2B d B ↔ ‖x‖ < 2 * B := by
  simp [openBall2B, Metric.mem_ball, dist_zero_right]

theorem isOpen_openBall2B (d : ℕ) (B : ℝ) : IsOpen (openBall2B d B) :=
  Metric.isOpen_ball

theorem measurableSet_openBall2B (d : ℕ) (B : ℝ) : MeasurableSet (openBall2B d B) :=
  (isOpen_openBall2B d B).measurableSet

theorem isBounded_openBall2B (d : ℕ) (B : ℝ) : Bornology.IsBounded (openBall2B d B) :=
  Metric.isBounded_ball

theorem isCompact_closure_openBall2B (d : ℕ) (B : ℝ) : IsCompact (closure (openBall2B d B)) :=
  (isBounded_openBall2B d B).isCompact_closure

/-- The localized space-time cylinder $\mathcal{B}_{T,B} = (0, T) \times \Omega(B)$. -/
def localizedCylinder (d : ℕ) (T B : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  Set.Ioo 0 T ×ˢ openBall2B d B

theorem localizedCylinder_def (d : ℕ) (T B : ℝ) :
    localizedCylinder d T B = Set.Ioo 0 T ×ˢ openBall2B d B := rfl

@[simp, grind =]
theorem mem_localizedCylinder_iff {d : ℕ} {T B : ℝ} {z : ℝ × EuclideanSpace ℝ (Fin d)} :
    z ∈ localizedCylinder d T B ↔ 0 < z.1 ∧ z.1 < T ∧ ‖z.2‖ < 2 * B := by
  simp [localizedCylinder, mem_openBall2B_iff, and_assoc]

theorem isOpen_localizedCylinder (d : ℕ) (T B : ℝ) : IsOpen (localizedCylinder d T B) :=
  isOpen_Ioo.prod (isOpen_openBall2B d B)

theorem measurableSet_localizedCylinder (d : ℕ) (T B : ℝ) :
    MeasurableSet (localizedCylinder d T B) :=
  (isOpen_localizedCylinder d T B).measurableSet

theorem localizedCylinder_subset_spaceTimeSlab (d : ℕ) (T B : ℝ) :
    localizedCylinder d T B ⊆ spaceTimeSlab d T :=
  Set.prod_mono Set.Subset.rfl (Set.subset_univ _)

theorem isBounded_localizedCylinder (d : ℕ) (T B : ℝ) :
    Bornology.IsBounded (localizedCylinder d T B) :=
  (Metric.isBounded_Ioo 0 T).prod (isBounded_openBall2B d B)

theorem isCompact_closure_localizedCylinder (d : ℕ) (T B : ℝ) :
    IsCompact (closure (localizedCylinder d T B)) :=
  (isBounded_localizedCylinder d T B).isCompact_closure

/-- The open spatial annulus $\{x \in \mathbb{R}^d : B < \|x\| < 2B\}$. -/
def annulusB (d : ℕ) (B : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | B < ‖x‖ ∧ ‖x‖ < 2 * B}

theorem annulusB_def (d : ℕ) (B : ℝ) :
    annulusB d B = {x | B < ‖x‖ ∧ ‖x‖ < 2 * B} := rfl

@[simp, grind =]
theorem mem_annulusB_iff {d : ℕ} {B : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ annulusB d B ↔ B < ‖x‖ ∧ ‖x‖ < 2 * B := Iff.rfl

theorem isOpen_annulusB (d : ℕ) (B : ℝ) : IsOpen (annulusB d B) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem measurableSet_annulusB (d : ℕ) (B : ℝ) : MeasurableSet (annulusB d B) :=
  (isOpen_annulusB d B).measurableSet

theorem annulusB_subset_openBall2B (d : ℕ) (B : ℝ) : annulusB d B ⊆ openBall2B d B :=
  fun _ hx ↦ mem_openBall2B_iff.mpr hx.2

end Domains

/-! ### 2. The $p$-Laplacian Flux and Carathéodory Operator Classes -/

section FluxOperators

/-- The $p$-Laplacian flux vector field $|w|^{p - 2} w$ on $\mathbb{R}^d$ (vanishing at $w = 0$). -/
def pLaplacianFlux {d : ℕ} (p : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ‖w‖ ^ (p - 2) • w

theorem pLaplacianFlux_def {d : ℕ} (p : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    pLaplacianFlux p w = ‖w‖ ^ (p - 2) • w := rfl

@[simp]
theorem pLaplacianFlux_zero {d : ℕ} (p : ℝ) : pLaplacianFlux (d := d) p 0 = 0 := by
  simp [pLaplacianFlux]

theorem norm_pLaplacianFlux {d : ℕ} {p : ℝ} (hp : 1 < p) (w : EuclideanSpace ℝ (Fin d)) :
    ‖pLaplacianFlux p w‖ = ‖w‖ ^ (p - 1) := by
  rw [pLaplacianFlux_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)]
  rcases eq_or_ne w 0 with rfl | hw
  · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
    calc ‖w‖ ^ (p - 2) * ‖w‖ = ‖w‖ ^ (p - 2) * ‖w‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖w‖ ^ (p - 1) := by rw [← Real.rpow_add hw0]; ring_nf

theorem inner_pLaplacianFlux_self {d : ℕ} {p : ℝ} (hp : 1 < p) (w : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (pLaplacianFlux p w) w = ‖w‖ ^ p := by
  rw [pLaplacianFlux_def, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rcases eq_or_ne w 0 with rfl | hw
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
    calc ‖w‖ ^ (p - 2) * ‖w‖ ^ (2 : ℕ)
        = ‖w‖ ^ (p - 2) * ‖w‖ ^ (2 : ℝ) := by rw [← Real.rpow_two]
      _ = ‖w‖ ^ p := by rw [← Real.rpow_add hw0]; ring_nf

theorem continuous_pLaplacianFlux {d : ℕ} {p : ℝ} (hp : 1 < p) :
    Continuous (pLaplacianFlux (d := d) p) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  rcases eq_or_ne w₀ 0 with rfl | hw₀
  · rw [ContinuousAt, pLaplacianFlux_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hc : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ (p - 1)) :=
      continuous_norm.rpow_const fun _ ↦ Or.inr (by linarith)
    have h0 : Tendsto (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using
        (hc.continuousAt (x := (0 : EuclideanSpace ℝ (Fin d)))).tendsto
    exact h0.congr fun w ↦ (norm_pLaplacianFlux hp w).symm
  · have hpow : ContinuousAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ (p - 2)) w₀ :=
      ContinuousAt.rpow continuous_norm.continuousAt continuousAt_const
        (Or.inl (norm_ne_zero_iff.mpr hw₀))
    have hcont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ (p - 2) • w) w₀ :=
      hpow.smul continuousAt_id
    change ContinuousAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ (p - 2) • w) w₀
    exact hcont

/-- Carathéodory condition on $A : \mathbb{R} \times \mathbb{R}^d \times \mathbb{R} \times
\mathbb{R}^d \to \mathbb{R}^d$: for a.e. $(t, x) \in (0, \infty) \times \mathbb{R}^d$,
$(u, w) \mapsto A(t, x, u, w)$ is continuous on $[0, \infty) \times \mathbb{R}^d$, and for all
$(u, w) \in [0, \infty) \times \mathbb{R}^d$, $(t, x) \mapsto A(t, x, u, w)$ is measurable on
$(0, \infty) \times \mathbb{R}^d$. -/
def IsCaratheodoryFlux (d : ℕ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ᵐ z ∂(volume.restrict (Set.Ioi 0 ×ˢ Set.univ)),
      ContinuousOn (fun uw : ℝ × EuclideanSpace ℝ (Fin d) ↦ A z.1 z.2 uw.1 uw.2)
        (Set.Ici 0 ×ˢ Set.univ)) ∧
    ∀ (u : ℝ) (w : EuclideanSpace ℝ (Fin d)), 0 ≤ u →
      AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ A z.1 z.2 u w)
        (volume.restrict (Set.Ioi 0 ×ˢ Set.univ))

theorem isCaratheodoryFlux_def (d : ℕ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) :
    IsCaratheodoryFlux d A =
      ((∀ᵐ z ∂(volume.restrict (Set.Ioi 0 ×ˢ Set.univ)),
          ContinuousOn (fun uw : ℝ × EuclideanSpace ℝ (Fin d) ↦ A z.1 z.2 uw.1 uw.2)
            (Set.Ici 0 ×ˢ Set.univ)) ∧
        ∀ (u : ℝ) (w : EuclideanSpace ℝ (Fin d)), 0 ≤ u →
          AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ A z.1 z.2 u w)
            (volume.restrict (Set.Ioi 0 ×ˢ Set.univ))) := rfl

theorem isCaratheodoryFlux_iff {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)} :
    IsCaratheodoryFlux d A ↔
      (∀ᵐ z ∂(volume.restrict (Set.Ioi 0 ×ˢ Set.univ)),
          ContinuousOn (fun uw : ℝ × EuclideanSpace ℝ (Fin d) ↦ A z.1 z.2 uw.1 uw.2)
            (Set.Ici 0 ×ˢ Set.univ)) ∧
        ∀ (u : ℝ) (w : EuclideanSpace ℝ (Fin d)), 0 ≤ u →
          AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ A z.1 z.2 u w)
            (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) := Iff.rfl

/-- Nemytskii measurability: a Carathéodory flux composed with a.e.-measurable, a.e.-nonnegative
inputs is a.e.-strongly measurable on any measure dominated by Lebesgue on $(0,\infty)\times
\mathbb{R}^d$. -/
theorem IsCaratheodoryFlux.aestronglyMeasurable_comp {d : ℕ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    (hA : IsCaratheodoryFlux d A)
    {μ : Measure (ℝ × EuclideanSpace ℝ (Fin d))}
    (hμ : μ ≪ volume.restrict (Set.Ioi 0 ×ˢ Set.univ))
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : AEStronglyMeasurable u μ) (hg : AEStronglyMeasurable g μ)
    (hu0 : ∀ᵐ z ∂μ, 0 ≤ u z) :
    AEStronglyMeasurable (fun z ↦ A z.1 z.2 (u z) (g z)) μ := by
  classical
  let Y := ℝ × EuclideanSpace ℝ (Fin d)
  let um := hu.mk u
  let gm := hg.mk g
  let y : ℝ × EuclideanSpace ℝ (Fin d) → Y := fun z ↦ (max (um z) 0, gm z)
  have hy_mem : ∀ z, y z ∈ (Set.Ici (0 : ℝ) ×ˢ Set.univ : Set Y) :=
    fun z ↦ ⟨le_max_right _ _, trivial⟩
  have hy_meas : Measurable y :=
    (hu.stronglyMeasurable_mk.measurable.max measurable_const).prodMk
      hg.stronglyMeasurable_mk.measurable
  obtain ⟨S, hS_count, hS_dense⟩ := TopologicalSpace.exists_countable_dense Y
  let _ : Countable S := hS_count
  let encS : Encodable S := Encodable.ofCountable S
  have hex0 : ∃ b : S, True :=
    let ⟨b, hb, _⟩ := Dense.exists_dist_lt hS_dense (0 : Y) zero_lt_one
    ⟨⟨b, hb⟩, trivial⟩
  let b₀ : S := hex0.choose
  let seq : ℕ → Y := fun k ↦
    let b : S := (encS.decode k).getD b₀
    (max b.1.1 0, b.1.2)
  have hseq_mem : ∀ k, seq k ∈ (Set.Ici (0 : ℝ) ×ˢ Set.univ : Set Y) :=
    fun k ↦ ⟨le_max_right _ _, trivial⟩
  have hseq_dense : ∀ x ∈ (Set.Ici (0 : ℝ) ×ˢ Set.univ : Set Y),
      ∀ r : ℝ, 0 < r → ∃ k, dist x (seq k) < r := by
    intro x hx r hr
    obtain ⟨b, hbS, hb⟩ := Dense.exists_dist_lt hS_dense x hr
    refine ⟨encS.encode ⟨b, hbS⟩, lt_of_le_of_lt ?_ hb⟩
    simp only [seq, encS.encodek, Option.getD_some]
    have h1 : |x.1 - max b.1 0| ≤ |x.1 - b.1| := by
      rcases le_total b.1 0 with hb0 | hb0
      · rw [max_eq_right hb0, sub_zero, abs_of_nonneg hx.1,
          abs_of_nonneg (sub_nonneg.mpr (hb0.trans hx.1))]
        linarith
      · rw [max_eq_left hb0]
    exact max_le (le_trans h1 (le_max_left _ _)) (le_max_right _ _)
  have hEx : ∀ (n : ℕ) z, ∃ k, dist (y z) (seq k) < 1 / (n + 1 : ℝ) :=
    fun n z ↦ hseq_dense (y z) (hy_mem z) (1 / (n + 1 : ℝ)) (by positivity)
  let Bset : ℕ → ℕ → Set (ℝ × EuclideanSpace ℝ (Fin d)) := fun n k ↦
    {z | dist (y z) (seq k) < 1 / (n + 1 : ℝ)}
  have hBmeas : ∀ n k, MeasurableSet (Bset n k) := fun n k ↦
    measurableSet_lt (hy_meas.dist measurable_const) measurable_const
  let Eset : ℕ → ℕ → Set (ℝ × EuclideanSpace ℝ (Fin d)) := fun n k ↦
    disjointed (Bset n) k
  have hEmeas : ∀ n k, MeasurableSet (Eset n k) := fun n k ↦
    MeasurableSet.disjointed (hBmeas n) k
  have hEdisj : ∀ n, Pairwise fun i j ↦ Disjoint (Eset n i) (Eset n j) :=
    fun n ↦ disjoint_disjointed (Bset n)
  let F : ℕ → ℕ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun n N z ↦
    ∑ k ∈ Finset.range N, (Eset n k).indicator (fun z ↦ A z.1 z.2 (seq k).1 (seq k).2) z
  let f : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun n z ↦
    A z.1 z.2 (seq (Nat.find (hEx n z))).1 (seq (Nat.find (hEx n z))).2
  have hF_meas : ∀ n N, AEStronglyMeasurable (F n N) μ := fun n N ↦
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      (((hA.2 (seq k).1 (seq k).2 (hseq_mem k).1).mono_ac hμ).indicator (hEmeas n k))
  have hf_lim : ∀ n z, Tendsto (fun N ↦ F n N z) atTop (𝓝 (f n z)) := by
    intro n z
    let k₀ := Nat.find (hEx n z)
    have hk₀_mem : z ∈ Bset n k₀ := Nat.find_spec (hEx n z)
    have hk₀_not : ∀ j < k₀, z ∉ Bset n j := fun j hj ↦ Nat.find_min (hEx n z) hj
    have hzE : z ∈ Eset n k₀ := by
      refine ⟨hk₀_mem, fun hzsup ↦ ?_⟩
      have hsub : (Finset.Iio k₀).sup (Bset n) ⊆ {w | w ≠ z} :=
        Finset.sup_le fun j hj _ hmem hzeq ↦ hk₀_not j (Finset.mem_Iio.mp hj) (hzeq ▸ hmem)
      exact hsub hzsup rfl
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (k₀ + 1)] with N hN
    simp only [F]
    rw [Finset.sum_eq_single k₀]
    · simp only [Set.indicator_of_mem hzE, f, k₀]
    · intro k _ hkne
      have hnot : z ∉ Eset n k := fun hzk ↦
        Set.disjoint_left.mp (hEdisj n hkne) hzk hzE
      simp [hnot]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hf_meas : ∀ n, AEStronglyMeasurable (f n) μ :=
    fun n ↦ aestronglyMeasurable_of_tendsto_ae atTop (hF_meas n) (Eventually.of_forall (hf_lim n))
  have hconv_ae : ∀ᵐ z ∂μ, Tendsto (fun n ↦ f n z) atTop (𝓝 (A z.1 z.2 (u z) (g z))) := by
    filter_upwards [hμ hA.1, hu.ae_eq_mk, hg.ae_eq_mk, hu0] with z hcont huz hgz hu0z
    have hyz : y z = (u z, g z) := by
      simp only [y, um, gm, ← huz, ← hgz, max_eq_left hu0z]
    have hcontAt : ContinuousWithinAt (fun uw : ℝ × EuclideanSpace ℝ (Fin d) ↦
        A z.1 z.2 uw.1 uw.2) (Set.Ici 0 ×ˢ Set.univ) (y z) :=
      hcont (y z) (hy_mem z)
    have hlim_seq : Tendsto (fun n ↦ seq (Nat.find (hEx n z))) atTop (𝓝 (y z)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_comm]
      have hd := Nat.find_spec (hEx n z)
      have hle : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by gcongr
      linarith
    have hlim := hcontAt.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_seq
        (Eventually.of_forall fun n ↦ hseq_mem _))
    simpa [Function.comp_def, f, hyz] using hlim
  exact aestronglyMeasurable_of_tendsto_ae atTop hf_meas hconv_ae

/-- Coercivity and growth condition (1.9) of Remark 1.3:
$\langle A(t,x,u,w), w \rangle \ge c_1 |w|^p$ and $|A(t,x,u,w)| \le c_2 |w|^{p-1}$. -/
def IsCoerciveBoundedFlux (d : ℕ) (p c₁ c₂ : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < c₁ ∧ 0 < c₂ ∧
    ∀ t x u w, 0 < t → 0 ≤ u →
      c₁ * ‖w‖ ^ p ≤ inner ℝ (A t x u w) w ∧ ‖A t x u w‖ ≤ c₂ * ‖w‖ ^ (p - 1)

theorem isCoerciveBoundedFlux_def (d : ℕ) (p c₁ c₂ : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) :
    IsCoerciveBoundedFlux d p c₁ c₂ A =
      (0 < c₁ ∧ 0 < c₂ ∧
        ∀ t x u w, 0 < t → 0 ≤ u →
          c₁ * ‖w‖ ^ p ≤ inner ℝ (A t x u w) w ∧ ‖A t x u w‖ ≤ c₂ * ‖w‖ ^ (p - 1)) := rfl

theorem isCoerciveBoundedFlux_iff {d : ℕ} {p c₁ c₂ : ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)} :
    IsCoerciveBoundedFlux d p c₁ c₂ A ↔
      0 < c₁ ∧ 0 < c₂ ∧
        ∀ t x u w, 0 < t → 0 ≤ u →
          c₁ * ‖w‖ ^ p ≤ inner ℝ (A t x u w) w ∧ ‖A t x u w‖ ≤ c₂ * ‖w‖ ^ (p - 1) := Iff.rfl

/-- Power-coercivity condition (1.10) of Remark 1.3:
$\langle A(t,x,u,w), w \rangle \ge c_3 |A(t,x,u,w)|^{p / (p - 1)}$. -/
def IsFluxPowerCoercive (d : ℕ) (p c₃ : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < c₃ ∧
    ∀ t x u w, 0 < t → 0 ≤ u →
      c₃ * ‖A t x u w‖ ^ (p / (p - 1)) ≤ inner ℝ (A t x u w) w

theorem isFluxPowerCoercive_def (d : ℕ) (p c₃ : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) :
    IsFluxPowerCoercive d p c₃ A =
      (0 < c₃ ∧
        ∀ t x u w, 0 < t → 0 ≤ u →
          c₃ * ‖A t x u w‖ ^ (p / (p - 1)) ≤ inner ℝ (A t x u w) w) := rfl

theorem isFluxPowerCoercive_iff {d : ℕ} {p c₃ : ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)} :
    IsFluxPowerCoercive d p c₃ A ↔
      0 < c₃ ∧
        ∀ t x u w, 0 < t → 0 ≤ u →
          c₃ * ‖A t x u w‖ ^ (p / (p - 1)) ≤ inner ℝ (A t x u w) w := Iff.rfl

theorem IsCoerciveBoundedFlux.isFluxPowerCoercive {d : ℕ} {p c₁ c₂ : ℝ} (hp : 1 < p)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    (h : IsCoerciveBoundedFlux d p c₁ c₂ A) :
    IsFluxPowerCoercive d p (c₁ / c₂ ^ (p / (p - 1))) A := by
  rcases h with ⟨hc₁, hc₂, hbd⟩
  have hexp : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  refine ⟨div_pos hc₁ (Real.rpow_pos_of_pos hc₂ _), fun t x u w ht hu ↦ ?_⟩
  obtain ⟨hco, hgr⟩ := hbd t x u w ht hu
  have hpow : ‖A t x u w‖ ^ (p / (p - 1)) ≤ (c₂ * ‖w‖ ^ (p - 1)) ^ (p / (p - 1)) :=
    Real.rpow_le_rpow (norm_nonneg _) hgr hexp.le
  rw [Real.mul_rpow hc₂.le (Real.rpow_nonneg (norm_nonneg w) _),
    ← Real.rpow_mul (norm_nonneg w), mul_div_cancel₀ _ (sub_ne_zero.mpr hp.ne')] at hpow
  calc c₁ / c₂ ^ (p / (p - 1)) * ‖A t x u w‖ ^ (p / (p - 1))
      ≤ c₁ / c₂ ^ (p / (p - 1)) * (c₂ ^ (p / (p - 1)) * ‖w‖ ^ p) := by gcongr
    _ = c₁ * ‖w‖ ^ p := by
        have hc₂p : c₂ ^ (p / (p - 1)) ≠ 0 := (Real.rpow_pos_of_pos hc₂ _).ne'
        field_simp [hc₂p]
    _ ≤ inner ℝ (A t x u w) w := hco

theorem pLaplacianFlux_isCaratheodoryFlux {d : ℕ} {p : ℝ} (hp : 1 < p) :
    IsCaratheodoryFlux d (fun _ _ _ w ↦ pLaplacianFlux p w) := by
  refine ⟨Eventually.of_forall fun _ ↦ ?_, fun _ w _ ↦ aestronglyMeasurable_const⟩
  exact ((continuous_pLaplacianFlux hp).comp continuous_snd).continuousOn

theorem pLaplacianFlux_isCoerciveBoundedFlux {d : ℕ} {p : ℝ} (hp : 1 < p) :
    IsCoerciveBoundedFlux d p 1 1 (fun _ _ _ w ↦ pLaplacianFlux p w) := by
  refine ⟨one_pos, one_pos, fun _ _ _ w _ _ ↦ ?_⟩
  rw [one_mul, one_mul, inner_pLaplacianFlux_self hp w, norm_pLaplacianFlux hp w]
  exact ⟨le_rfl, le_rfl⟩

theorem pLaplacianFlux_isFluxPowerCoercive {d : ℕ} {p : ℝ} (hp : 1 < p) :
    IsFluxPowerCoercive d p 1 (fun _ _ _ w ↦ pLaplacianFlux p w) := by
  simpa using (pLaplacianFlux_isCoerciveBoundedFlux (d := d) hp).isFluxPowerCoercive hp

end FluxOperators

/-! ### 3. Space-Time Function Spaces, Weak Derivatives, and Weak Solutions -/

section WeakDerivativePredicates

/-- Spatial weak gradient on the half-space $(0, \infty) \times \mathbb{R}^d$. -/
def HasHalfSpaceWeakGrad {d : ℕ} (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
    TauCeti.HasWeakFDerivOn volume ⊤ (fun x ↦ u (t, x)) (fun x ↦ innerSL ℝ (g (t, x)))

theorem hasHalfSpaceWeakGrad_def {d : ℕ} (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    HasHalfSpaceWeakGrad u g =
      (∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
        TauCeti.HasWeakFDerivOn volume ⊤ (fun x ↦ u (t, x)) (fun x ↦ innerSL ℝ (g (t, x)))) := rfl

theorem hasHalfSpaceWeakGrad_iff {d : ℕ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    HasHalfSpaceWeakGrad u g ↔
      ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
        TauCeti.HasWeakFDerivOn volume ⊤ (fun x ↦ u (t, x))
          (fun x ↦ innerSL ℝ (g (t, x))) := Iff.rfl

private theorem ae_prod_restrict_of_ae_slice {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set α} {t : Set β}
    {P : α × β → Prop} (hPm : MeasurableSet {z | P z})
    (hslice : ∀ᵐ x ∂μ.restrict s, ∀ᵐ y ∂ν.restrict t, P (x, y)) :
    ∀ᵐ z ∂(μ.prod ν).restrict (s ×ˢ t), P z := by
  rw [← Measure.prod_restrict s t]
  exact (Measure.ae_prod_iff_ae_ae hPm).mpr hslice

private theorem ae_slice_of_ae_prod_restrict {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set α} {t : Set β}
    {P : α × β → Prop}
    (hprod : ∀ᵐ z ∂(μ.prod ν).restrict (s ×ˢ t), P z) :
    ∀ᵐ x ∂μ.restrict s, ∀ᵐ y ∂ν.restrict t, P (x, y) := by
  rw [← Measure.prod_restrict s t] at hprod
  exact Measure.ae_ae_of_ae_prod hprod

theorem HasHalfSpaceWeakGrad.ae_eq {d : ℕ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h₁ : HasHalfSpaceWeakGrad u g₁) (h₂ : HasHalfSpaceWeakGrad u g₂)
    (hm₁ : AEStronglyMeasurable g₁ (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)))
    (hm₂ : AEStronglyMeasurable g₂ (volume.restrict (Set.Ioi 0 ×ˢ Set.univ))) :
    g₁ =ᵐ[volume.restrict (Set.Ioi 0 ×ˢ Set.univ)] g₂ := by
  let gm₁ := hm₁.mk g₁
  let gm₂ := hm₂.mk g₂
  have heq : gm₁ =ᵐ[volume.restrict (Set.Ioi 0 ×ˢ Set.univ)] gm₂ := by
    have hslice₁ : ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
        ∀ᵐ x ∂volume, gm₁ (t, x) = g₁ (t, x) := by
      simpa [Measure.restrict_univ] using ae_slice_of_ae_prod_restrict hm₁.ae_eq_mk.symm
    have hslice₂ : ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
        ∀ᵐ x ∂volume, gm₂ (t, x) = g₂ (t, x) := by
      simpa [Measure.restrict_univ] using ae_slice_of_ae_prod_restrict hm₂.ae_eq_mk.symm
    have hmeas_eq : MeasurableSet
        {z : ℝ × EuclideanSpace ℝ (Fin d) | gm₁ z = gm₂ z} :=
      measurableSet_eq_fun hm₁.stronglyMeasurable_mk.measurable hm₂.stronglyMeasurable_mk.measurable
    refine ae_prod_restrict_of_ae_slice hmeas_eq ?_
    filter_upwards [h₁, h₂, hslice₁, hslice₂] with t ht₁ ht₂ hs₁ hs₂
    have hD := ht₁.ae_eq ht₂
    simp only [Opens.coe_top, Measure.restrict_univ] at hD ⊢
    filter_upwards [hD, hs₁, hs₂] with x hx h1 h2
    rw [h1, h2]
    exact innerSL_inj.mp hx
  exact hm₁.ae_eq_mk.trans (heq.trans hm₂.ae_eq_mk.symm)

/-- Spatial weak gradient on the space-time slab $Q_T = (0, T) \times \mathbb{R}^d$. -/
def HasSlabWeakGrad {d : ℕ} (T : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
    TauCeti.HasWeakFDerivOn volume ⊤ (fun x ↦ u (t, x)) (fun x ↦ innerSL ℝ (g (t, x)))

theorem hasSlabWeakGrad_def {d : ℕ} (T : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    HasSlabWeakGrad T u g =
      (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        TauCeti.HasWeakFDerivOn volume ⊤ (fun x ↦ u (t, x))
          (fun x ↦ innerSL ℝ (g (t, x)))) := rfl

theorem hasSlabWeakGrad_iff {d : ℕ} {T : ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    HasSlabWeakGrad T u g ↔
      ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        TauCeti.HasWeakFDerivOn volume ⊤ (fun x ↦ u (t, x))
          (fun x ↦ innerSL ℝ (g (t, x))) := Iff.rfl

theorem HasSlabWeakGrad.mono {d : ℕ} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : HasSlabWeakGrad T₂ u g) : HasSlabWeakGrad T₁ u g :=
  ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hT) le_rfl) h

theorem HasSlabWeakGrad.ae_eq {d : ℕ} {T : ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h₁ : HasSlabWeakGrad T u g₁) (h₂ : HasSlabWeakGrad T u g₂)
    (hm₁ : AEStronglyMeasurable g₁ (volume.restrict (spaceTimeSlab d T)))
    (hm₂ : AEStronglyMeasurable g₂ (volume.restrict (spaceTimeSlab d T))) :
    g₁ =ᵐ[volume.restrict (spaceTimeSlab d T)] g₂ := by
  let gm₁ := hm₁.mk g₁
  let gm₂ := hm₂.mk g₂
  have heq : gm₁ =ᵐ[volume.restrict (spaceTimeSlab d T)] gm₂ := by
    have hslice₁ : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∀ᵐ x ∂volume, gm₁ (t, x) = g₁ (t, x) := by
      simpa [Measure.restrict_univ] using ae_slice_of_ae_prod_restrict hm₁.ae_eq_mk.symm
    have hslice₂ : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∀ᵐ x ∂volume, gm₂ (t, x) = g₂ (t, x) := by
      simpa [Measure.restrict_univ] using ae_slice_of_ae_prod_restrict hm₂.ae_eq_mk.symm
    have hmeas_eq : MeasurableSet
        {z : ℝ × EuclideanSpace ℝ (Fin d) | gm₁ z = gm₂ z} :=
      measurableSet_eq_fun hm₁.stronglyMeasurable_mk.measurable hm₂.stronglyMeasurable_mk.measurable
    refine ae_prod_restrict_of_ae_slice hmeas_eq ?_
    filter_upwards [h₁, h₂, hslice₁, hslice₂] with t ht₁ ht₂ hs₁ hs₂
    have hD := ht₁.ae_eq ht₂
    simp only [Opens.coe_top, Measure.restrict_univ] at hD ⊢
    filter_upwards [hD, hs₁, hs₂] with x hx h1 h2
    rw [h1, h2]
    exact innerSL_inj.mp hx
  exact hm₁.ae_eq_mk.trans (heq.trans hm₂.ae_eq_mk.symm)

/-- Weak time derivative on the space-time slab $Q_T = (0, T) \times \mathbb{R}^d$. -/
def HasSlabWeakTimeDeriv {d : ℕ} (T : ℝ) (u ut : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  TauCeti.HasWeakLineDerivOn volume ⟨spaceTimeSlab d T, isOpen_spaceTimeSlab d T⟩ u ut (1, 0)

theorem hasSlabWeakTimeDeriv_def {d : ℕ} (T : ℝ) (u ut : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    HasSlabWeakTimeDeriv T u ut =
      TauCeti.HasWeakLineDerivOn volume ⟨spaceTimeSlab d T, isOpen_spaceTimeSlab d T⟩ u ut
        (1, 0) := rfl

theorem hasSlabWeakTimeDeriv_iff {d : ℕ} {T : ℝ} {u ut : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    HasSlabWeakTimeDeriv T u ut ↔
      TauCeti.HasWeakLineDerivOn volume ⟨spaceTimeSlab d T, isOpen_spaceTimeSlab d T⟩ u ut
        (1, 0) := Iff.rfl

theorem HasSlabWeakTimeDeriv.mono {d : ℕ} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {u ut : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h : HasSlabWeakTimeDeriv T₂ u ut) :
    HasSlabWeakTimeDeriv T₁ u ut :=
  TauCeti.HasWeakLineDerivOn.mono h (spaceTimeSlab_mono hT)

theorem HasSlabWeakTimeDeriv.ae_eq {d : ℕ} {T : ℝ} {u ut₁ ut₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : HasSlabWeakTimeDeriv T u ut₁) (h₂ : HasSlabWeakTimeDeriv T u ut₂) :
    ut₁ =ᵐ[volume.restrict (spaceTimeSlab d T)] ut₂ :=
  TauCeti.HasWeakLineDerivOn.ae_eq h₁ h₂

end WeakDerivativePredicates

section FunctionSpaces

/-- Local space-time Lebesgue space $L^r((0, T), L^r_{\mathrm{loc}}(\mathbb{R}^d))$: $u$ belongs
to $L^r((0, T) \times K)$ for every compact $K \subseteq \mathbb{R}^d$. -/
def MemLocalSpaceTimeLp (d : ℕ) (r : ℝ≥0∞) (T : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
    MemLp u r (volume.restrict (Set.Ioo 0 T ×ˢ K))

theorem memLocalSpaceTimeLp_def (d : ℕ) (r : ℝ≥0∞) (T : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    MemLocalSpaceTimeLp d r T u =
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
        MemLp u r (volume.restrict (Set.Ioo 0 T ×ˢ K))) := rfl

theorem memLocalSpaceTimeLp_iff {d : ℕ} {r : ℝ≥0∞} {T : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    MemLocalSpaceTimeLp d r T u ↔
      ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
        MemLp u r (volume.restrict (Set.Ioo 0 T ×ˢ K)) := Iff.rfl

theorem MemLocalSpaceTimeLp.mono {d : ℕ} {r : ℝ≥0∞} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLocalSpaceTimeLp d r T₂ u) :
    MemLocalSpaceTimeLp d r T₁ u := fun K hK ↦
  (hu K hK).mono_measure (Measure.restrict_mono (Set.prod_mono (Set.Ioo_subset_Ioo_right hT)
    Set.Subset.rfl) le_rfl)

theorem MemLocalSpaceTimeLp.mono_exponent {d : ℕ} {r₁ r₂ : ℝ≥0∞} {T : ℝ} (hr : r₁ ≤ r₂)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLocalSpaceTimeLp d r₂ T u) :
    MemLocalSpaceTimeLp d r₁ T u := fun K hK ↦ by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T ×ˢ K)) := by
    refine isFiniteMeasure_restrict.2 ?_
    change ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (Set.Ioo 0 T ×ˢ K) ≠ ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (lt_top_iff_ne_top.mp (by simp)) hK.measure_lt_top.ne
  exact (hu K hK).mono_exponent hr

/-- Bochner-Sobolev space $L^p((0, T), W^{1,p}_{\mathrm{loc}}(\mathbb{R}^d))$. -/
def MemLpTimeW1pLoc (d : ℕ) (p : ℝ≥0∞) (T : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  MemLocalSpaceTimeLp d p T u ∧
    ∃ g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      HasSlabWeakGrad T u g ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
          MemLp g p (volume.restrict (Set.Ioo 0 T ×ˢ K))

theorem memLpTimeW1pLoc_def (d : ℕ) (p : ℝ≥0∞) (T : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    MemLpTimeW1pLoc d p T u =
      (MemLocalSpaceTimeLp d p T u ∧
        ∃ g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          HasSlabWeakGrad T u g ∧
            ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
              MemLp g p (volume.restrict (Set.Ioo 0 T ×ˢ K))) := rfl

theorem memLpTimeW1pLoc_iff {d : ℕ} {p : ℝ≥0∞} {T : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    MemLpTimeW1pLoc d p T u ↔
      MemLocalSpaceTimeLp d p T u ∧
        ∃ g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          HasSlabWeakGrad T u g ∧
            ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
              MemLp g p (volume.restrict (Set.Ioo 0 T ×ˢ K)) := Iff.rfl

theorem MemLpTimeW1pLoc.mono {d : ℕ} {p : ℝ≥0∞} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLpTimeW1pLoc d p T₂ u) :
    MemLpTimeW1pLoc d p T₁ u := by
  refine ⟨hu.1.mono hT, ?_⟩
  obtain ⟨g, hg, hgm⟩ := hu.2
  exact ⟨g, hg.mono hT, fun K hK ↦
    (hgm K hK).mono_measure (Measure.restrict_mono
      (Set.prod_mono (Set.Ioo_subset_Ioo_right hT) Set.Subset.rfl) le_rfl)⟩

private theorem aestronglyMeasurable_spaceTimeSlab_of_forall_compact {d : ℕ} {T : ℝ}
    {F : Type*} [NormedAddCommGroup F] {f : ℝ × EuclideanSpace ℝ (Fin d) → F}
    (hf : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 T ×ˢ K))) :
    AEStronglyMeasurable f (volume.restrict (spaceTimeSlab d T)) := by
  have huniv : spaceTimeSlab d T =
      ⋃ n : ℕ, Set.Ioo 0 T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n := by
    ext ⟨t, x⟩
    simp only [mem_spaceTimeSlab_iff, Set.mem_iUnion, Set.mem_prod, Set.mem_Ioo,
      Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨ht0, htT⟩
      obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
      exact ⟨n, ⟨ht0, htT⟩, hn⟩
    · rintro ⟨_, ⟨ht0, htT⟩, _⟩
      exact ⟨ht0, htT⟩
  rw [huniv]
  exact aestronglyMeasurable_iUnion_iff.mpr fun n ↦ hf _ (isCompact_closedBall 0 n)

/-- Chosen spatial weak gradient of $u$ on the slab $Q_T$, agreeing a.e. with any locally
measurable spatial weak gradient. -/
def slabWeakGrad {d : ℕ} (T : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ g, HasSlabWeakGrad T u g ∧
      AEStronglyMeasurable g (volume.restrict (spaceTimeSlab d T))
    then h.choose else 0

theorem MemLpTimeW1pLoc.hasSlabWeakGrad {d : ℕ} {p : ℝ≥0∞} {T : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLpTimeW1pLoc d p T u) :
    HasSlabWeakGrad T u (slabWeakGrad T u) := by
  classical
  obtain ⟨g, hg, hgm⟩ := hu.2
  have hex : ∃ g', HasSlabWeakGrad T u g' ∧
      AEStronglyMeasurable g' (volume.restrict (spaceTimeSlab d T)) :=
    ⟨g, hg, aestronglyMeasurable_spaceTimeSlab_of_forall_compact
      fun K hK ↦ (hgm K hK).aestronglyMeasurable⟩
  rw [slabWeakGrad]
  split_ifs with h
  · exact h.choose_spec.1
  · exact absurd hex h

theorem MemLpTimeW1pLoc.slabWeakGrad_aestronglyMeasurable {d : ℕ} {p : ℝ≥0∞} {T : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLpTimeW1pLoc d p T u) :
    AEStronglyMeasurable (slabWeakGrad T u) (volume.restrict (spaceTimeSlab d T)) := by
  classical
  obtain ⟨g, hg, hgm⟩ := hu.2
  have hex : ∃ g', HasSlabWeakGrad T u g' ∧
      AEStronglyMeasurable g' (volume.restrict (spaceTimeSlab d T)) :=
    ⟨g, hg, aestronglyMeasurable_spaceTimeSlab_of_forall_compact
      fun K hK ↦ (hgm K hK).aestronglyMeasurable⟩
  rw [slabWeakGrad]
  split_ifs with h
  · exact h.choose_spec.2
  · exact absurd hex h

theorem MemLpTimeW1pLoc.slabWeakGrad_ae_eq {d : ℕ} {p : ℝ≥0∞} {T : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLpTimeW1pLoc d p T u)
    {g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : HasSlabWeakGrad T u g)
    (hgm : AEStronglyMeasurable g (volume.restrict (spaceTimeSlab d T))) :
    slabWeakGrad T u =ᵐ[volume.restrict (spaceTimeSlab d T)] g :=
  hu.hasSlabWeakGrad.ae_eq hg hu.slabWeakGrad_aestronglyMeasurable hgm

theorem MemLpTimeW1pLoc.slabWeakGrad_memLp {d : ℕ} {p : ℝ≥0∞} {T : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLpTimeW1pLoc d p T u)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    MemLp (slabWeakGrad T u) p (volume.restrict (Set.Ioo 0 T ×ˢ K)) := by
  obtain ⟨g, hg, hgm⟩ := hu.2
  have hae := hu.slabWeakGrad_ae_eq hg
    (aestronglyMeasurable_spaceTimeSlab_of_forall_compact
      fun K' hK' ↦ (hgm K' hK').aestronglyMeasurable)
  exact (hgm K hK).ae_eq (ae_mono (Measure.restrict_mono
    (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)) le_rfl) hae.symm)

theorem slabWeakGrad_mono_ae {d : ℕ} {p₁ p₂ : ℝ≥0∞} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁ : MemLpTimeW1pLoc d p₁ T₁ u) (hu₂ : MemLpTimeW1pLoc d p₂ T₂ u) :
    slabWeakGrad T₁ u =ᵐ[volume.restrict (spaceTimeSlab d T₁)] slabWeakGrad T₂ u :=
  hu₁.slabWeakGrad_ae_eq (hu₂.hasSlabWeakGrad.mono hT)
    (hu₂.slabWeakGrad_aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (spaceTimeSlab_mono hT) le_rfl))

/-- Bochner-Sobolev space $W^{1,2}((0, T), L^2_{\mathrm{loc}}(\mathbb{R}^d))$. -/
def MemW12TimeL2Loc (d : ℕ) (T : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  MemLocalSpaceTimeLp d 2 T u ∧
    ∃ ut : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      HasSlabWeakTimeDeriv T u ut ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
          MemLp ut 2 (volume.restrict (Set.Ioo 0 T ×ˢ K))

theorem memW12TimeL2Loc_def (d : ℕ) (T : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    MemW12TimeL2Loc d T u =
      (MemLocalSpaceTimeLp d 2 T u ∧
        ∃ ut : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
          HasSlabWeakTimeDeriv T u ut ∧
            ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
              MemLp ut 2 (volume.restrict (Set.Ioo 0 T ×ˢ K))) := rfl

theorem memW12TimeL2Loc_iff {d : ℕ} {T : ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    MemW12TimeL2Loc d T u ↔
      MemLocalSpaceTimeLp d 2 T u ∧
        ∃ ut : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
          HasSlabWeakTimeDeriv T u ut ∧
            ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
              MemLp ut 2 (volume.restrict (Set.Ioo 0 T ×ˢ K)) := Iff.rfl

theorem MemW12TimeL2Loc.mono {d : ℕ} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemW12TimeL2Loc d T₂ u) :
    MemW12TimeL2Loc d T₁ u := by
  refine ⟨hu.1.mono hT, ?_⟩
  obtain ⟨ut, hut, hutm⟩ := hu.2
  exact ⟨ut, hut.mono hT, fun K hK ↦
    (hutm K hK).mono_measure (Measure.restrict_mono
      (Set.prod_mono (Set.Ioo_subset_Ioo_right hT) Set.Subset.rfl) le_rfl)⟩

/-- Chosen weak time derivative of $u$ on the slab $Q_T$. -/
def slabWeakTimeDeriv {d : ℕ} (T : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    ℝ × EuclideanSpace ℝ (Fin d) → ℝ := by
  classical
  exact if h : ∃ ut, HasSlabWeakTimeDeriv T u ut ∧
      AEStronglyMeasurable ut (volume.restrict (spaceTimeSlab d T))
    then h.choose else 0

theorem MemW12TimeL2Loc.hasSlabWeakTimeDeriv {d : ℕ} {T : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemW12TimeL2Loc d T u) :
    HasSlabWeakTimeDeriv T u (slabWeakTimeDeriv T u) := by
  classical
  obtain ⟨ut, hut, hutm⟩ := hu.2
  have hex : ∃ ut', HasSlabWeakTimeDeriv T u ut' ∧
      AEStronglyMeasurable ut' (volume.restrict (spaceTimeSlab d T)) :=
    ⟨ut, hut, aestronglyMeasurable_spaceTimeSlab_of_forall_compact
      fun K hK ↦ (hutm K hK).aestronglyMeasurable⟩
  rw [slabWeakTimeDeriv]
  split_ifs with h
  · exact h.choose_spec.1
  · exact absurd hex h

theorem MemW12TimeL2Loc.slabWeakTimeDeriv_aestronglyMeasurable {d : ℕ} {T : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemW12TimeL2Loc d T u) :
    AEStronglyMeasurable (slabWeakTimeDeriv T u) (volume.restrict (spaceTimeSlab d T)) := by
  classical
  obtain ⟨ut, hut, hutm⟩ := hu.2
  have hex : ∃ ut', HasSlabWeakTimeDeriv T u ut' ∧
      AEStronglyMeasurable ut' (volume.restrict (spaceTimeSlab d T)) :=
    ⟨ut, hut, aestronglyMeasurable_spaceTimeSlab_of_forall_compact
      fun K hK ↦ (hutm K hK).aestronglyMeasurable⟩
  rw [slabWeakTimeDeriv]
  split_ifs with h
  · exact h.choose_spec.2
  · exact absurd hex h

theorem MemW12TimeL2Loc.slabWeakTimeDeriv_ae_eq {d : ℕ} {T : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemW12TimeL2Loc d T u)
    {ut : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hut : HasSlabWeakTimeDeriv T u ut) :
    slabWeakTimeDeriv T u =ᵐ[volume.restrict (spaceTimeSlab d T)] ut :=
  hu.hasSlabWeakTimeDeriv.ae_eq hut

theorem MemW12TimeL2Loc.slabWeakTimeDeriv_memLp {d : ℕ} {T : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemW12TimeL2Loc d T u)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    MemLp (slabWeakTimeDeriv T u) 2 (volume.restrict (Set.Ioo 0 T ×ˢ K)) := by
  obtain ⟨ut, hut, hutm⟩ := hu.2
  have hae := hu.slabWeakTimeDeriv_ae_eq hut
  exact (hutm K hK).ae_eq (ae_mono (Measure.restrict_mono
    (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)) le_rfl) hae.symm)

theorem slabWeakTimeDeriv_mono_ae {d : ℕ} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₁ : MemW12TimeL2Loc d T₁ u) (hu₂ : MemW12TimeL2Loc d T₂ u) :
    slabWeakTimeDeriv T₁ u =ᵐ[volume.restrict (spaceTimeSlab d T₁)] slabWeakTimeDeriv T₂ u :=
  hu₁.slabWeakTimeDeriv_ae_eq (hu₂.hasSlabWeakTimeDeriv.mono hT)

/-- Continuity $u \in C([0, T], L^2_{\mathrm{loc}}(\mathbb{R}^d))$. -/
def ContTimeL2Loc (d : ℕ) (T : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, MeasureTheory.MemLpLoc (fun x ↦ u (t, x)) 2 Set.univ volume) ∧
    ∀ (K : Set (EuclideanSpace ℝ (Fin d))), IsCompact K →
      ∃ U : Set.Icc 0 T → Lp ℝ 2 (volume.restrict K),
        Continuous U ∧ ∀ t : Set.Icc 0 T, U t =ᵐ[volume.restrict K] fun x ↦ u (t.1, x)

theorem contTimeL2Loc_def (d : ℕ) (T : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    ContTimeL2Loc d T u =
      ((∀ t ∈ Set.Icc 0 T, MeasureTheory.MemLpLoc (fun x ↦ u (t, x)) 2 Set.univ volume) ∧
        ∀ (K : Set (EuclideanSpace ℝ (Fin d))), IsCompact K →
          ∃ U : Set.Icc 0 T → Lp ℝ 2 (volume.restrict K),
            Continuous U ∧ ∀ t : Set.Icc 0 T, U t =ᵐ[volume.restrict K] fun x ↦ u (t.1, x)) :=
  rfl

theorem contTimeL2Loc_iff {d : ℕ} {T : ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    ContTimeL2Loc d T u ↔
      (∀ t ∈ Set.Icc 0 T, MeasureTheory.MemLpLoc (fun x ↦ u (t, x)) 2 Set.univ volume) ∧
        ∀ (K : Set (EuclideanSpace ℝ (Fin d))), IsCompact K →
          ∃ U : Set.Icc 0 T → Lp ℝ 2 (volume.restrict K),
            Continuous U ∧ ∀ t : Set.Icc 0 T, U t =ᵐ[volume.restrict K] fun x ↦ u (t.1, x) :=
  Iff.rfl

theorem ContTimeL2Loc.mono {d : ℕ} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContTimeL2Loc d T₂ u) :
    ContTimeL2Loc d T₁ u := by
  refine ⟨fun t ht ↦ hu.1 t ⟨ht.1, ht.2.trans hT⟩, fun K hK ↦ ?_⟩
  obtain ⟨U, hUc, hUeq⟩ := hu.2 K hK
  let ι : Set.Icc 0 T₁ → Set.Icc 0 T₂ := fun t ↦ ⟨t.1, t.2.1, t.2.2.trans hT⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  exact ⟨U ∘ ι, hUc.comp hι, fun t ↦ hUeq (ι t)⟩

/-- If $u \in C([0, T], L^2_{\mathrm{loc}}(\mathbb{R}^d))$ is a.e. nonnegative on
$Q_T = (0, T) \times \mathbb{R}^d$ for $T > 0$, then $u(0, \cdot) \ge 0$ a.e. on $\mathbb{R}^d$. -/
theorem ContTimeL2Loc.ae_nonneg_init_of_ae_nonneg {d : ℕ} {T : ℝ} (hT : 0 < T)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContTimeL2Loc d T u)
    (hun : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), 0 ≤ u (0, x) := by
  have hun_slice : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ∀ᵐ x ∂volume, 0 ≤ u (t, x) := by
    simpa [Measure.restrict_univ] using ae_slice_of_ae_prod_restrict hun
  have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) =
      ⋃ n : ℕ, Metric.closedBall 0 (n : ℝ) := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, true_iff]
    exact exists_nat_ge ‖x‖
  rw [← Measure.restrict_univ (μ := volume), huniv, ae_restrict_iUnion_iff]
  intro n
  obtain ⟨U, hUc, hUeq⟩ := hu.2 (Metric.closedBall 0 n) (isCompact_closedBall 0 n)
  have hmem : ∀ m : ℕ, ∃ t : ℝ, t ∈ Set.Ioo 0 (min T (1 / (m + 1 : ℝ))) ∧
      ∀ᵐ x ∂volume, 0 ≤ u (t, x) := by
    intro m
    have hpos : 0 < min T (1 / (m + 1 : ℝ)) := lt_min hT (by positivity)
    have hne : (ae (volume.restrict (Set.Ioo 0 (min T (1 / (m + 1 : ℝ)))))).NeBot :=
      ae_restrict_neBot.2 (by rw [Real.volume_Ioo]; positivity)
    have hsub : Set.Ioo 0 (min T (1 / (m + 1 : ℝ))) ⊆ Set.Ioo 0 T :=
      Set.Ioo_subset_Ioo_right (min_le_left _ _)
    obtain ⟨t, ht1, ht2⟩ := ((ae_restrict_mem (μ := volume) measurableSet_Ioo).and
      (ae_mono (Measure.restrict_mono hsub le_rfl) hun_slice)).exists
    exact ⟨t, ht1, ht2⟩
  choose ts hts_mem hts_nn using hmem
  have hts_Icc : ∀ m, ts m ∈ Set.Icc 0 T :=
    fun m ↦ ⟨(hts_mem m).1.le, (hts_mem m).2.le.trans (min_le_left _ _)⟩
  have hts_tend : Tendsto (fun m ↦ (⟨ts m, hts_Icc m⟩ : Set.Icc 0 T)) atTop
      (𝓝 ⟨0, le_rfl, hT.le⟩) := by
    rw [tendsto_subtype_rng]
    exact squeeze_zero (fun m ↦ (hts_mem m).1.le)
      (fun m ↦ (hts_mem m).2.le.trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hU_tend : Tendsto (fun m ↦ U ⟨ts m, hts_Icc m⟩) atTop (𝓝 (U ⟨0, le_rfl, hT.le⟩)) :=
    (hUc.continuousAt.tendsto).comp hts_tend
  obtain ⟨ns, -, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hU_tend).exists_seq_tendsto_ae
  have hae_ts : ∀ᵐ x ∂volume.restrict (Metric.closedBall 0 n),
      ∀ m, U ⟨ts (ns m), hts_Icc (ns m)⟩ x = u (ts (ns m), x) :=
    ae_all_iff.mpr fun m ↦ hUeq ⟨ts (ns m), hts_Icc (ns m)⟩
  have hae_nn : ∀ᵐ x ∂volume.restrict (Metric.closedBall 0 n),
      ∀ m, 0 ≤ u (ts (ns m), x) :=
    ae_all_iff.mpr fun m ↦ ae_mono Measure.restrict_le_self (hts_nn (ns m))
  filter_upwards [hUeq ⟨0, le_rfl, hT.le⟩, hns_ae, hae_ts, hae_nn] with x hx0 hx_lim hx_eq hx_nn
  rw [← hx0]
  exact ge_of_tendsto hx_lim (Eventually.of_forall fun m ↦ by rw [hx_eq m]; exact hx_nn m)

/-- Compact slab support: $\mathrm{supp}(\varphi|_{[0,\infty)\times\mathbb{R}^d})$ is a compact
subset of $[0, T] \times \mathbb{R}^d$. -/
def HasCompactSlabSupport (d : ℕ) (T : ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  let φ_half : Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ φ (z.1, z.2)
  IsCompact (tsupport φ_half) ∧
    tsupport φ_half ⊆ (Subtype.val ⁻¹' Set.Icc 0 T) ×ˢ Set.univ

theorem hasCompactSlabSupport_def (d : ℕ) (T : ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    HasCompactSlabSupport d T φ =
      let φ_half : Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ φ (z.1, z.2)
      (IsCompact (tsupport φ_half) ∧
        tsupport φ_half ⊆ (Subtype.val ⁻¹' Set.Icc 0 T) ×ˢ Set.univ) := rfl

theorem hasCompactSlabSupport_iff {d : ℕ} {T : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    HasCompactSlabSupport d T φ ↔
      let φ_half : Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ φ (z.1, z.2)
      IsCompact (tsupport φ_half) ∧
        tsupport φ_half ⊆ (Subtype.val ⁻¹' Set.Icc 0 T) ×ˢ Set.univ := Iff.rfl

theorem hasCompactSlabSupport_iff_exists_radius {d : ℕ} {T : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    HasCompactSlabSupport d T φ ↔
      ∃ R > 0, ∀ t ≥ 0, ∀ x, φ (t, x) ≠ 0 → t ≤ T ∧ ‖x‖ ≤ R := by
  let φ_half : Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ φ (z.1, z.2)
  constructor
  · rintro ⟨hcpt, hsub⟩
    obtain ⟨R, hR⟩ := (hcpt.image continuous_snd).isBounded.exists_norm_le
    refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht x hx ↦ ?_⟩
    have hz : (⟨t, ht⟩, x) ∈ tsupport φ_half := subset_tsupport φ_half hx
    have h1 := (hsub hz).1
    have h2 : ‖x‖ ≤ R := hR x ⟨(⟨t, ht⟩, x), hz, rfl⟩
    exact ⟨h1.2, h2.trans (le_max_left _ _)⟩
  · rintro ⟨R, _, hbd⟩
    let K_t : Set (Set.Ici (0 : ℝ)) := Subtype.val ⁻¹' Set.Icc 0 T
    let K_x : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R
    have hKt : IsCompact K_t := by
      have himg : K_t =
          (fun x : Set.Icc (0 : ℝ) T ↦ (⟨x.1, x.2.1⟩ : Set.Ici (0 : ℝ))) '' Set.univ := by
        ext ⟨t, ht⟩
        simp only [K_t, Set.mem_preimage, Set.mem_Icc, Set.mem_image, Set.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨⟨t, h⟩, rfl⟩, fun ⟨⟨y, hy⟩, hyeq⟩ ↦ by
          have : y = t := congrArg Subtype.val hyeq
          simpa [this] using hy⟩
      rw [himg]
      exact isCompact_univ.image (continuous_subtype_val.subtype_mk _)
    have hKx : IsCompact K_x := isCompact_closedBall 0 R
    have hK_prod : IsCompact (K_t ×ˢ K_x) := hKt.prod hKx
    have hK_closed : IsClosed (K_t ×ˢ K_x) := hK_prod.isClosed
    have hsupp : Function.support φ_half ⊆ K_t ×ˢ K_x := by
      rintro ⟨⟨t, ht⟩, x⟩ hx
      obtain ⟨htT, hxR⟩ := hbd t ht x hx
      exact ⟨⟨ht, htT⟩, Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hxR)⟩
    have htsupp : tsupport φ_half ⊆ K_t ×ˢ K_x := closure_minimal hsupp hK_closed
    exact ⟨hK_prod.of_isClosed_subset (isClosed_tsupport _) htsupp,
      htsupp.trans (Set.prod_mono Set.Subset.rfl (Set.subset_univ _))⟩

theorem HasCompactSlabSupport.mono {d : ℕ} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : HasCompactSlabSupport d T₁ φ) :
    HasCompactSlabSupport d T₂ φ :=
  ⟨hφ.1, hφ.2.trans (Set.prod_mono (fun _ ht ↦ ⟨ht.1, ht.2.trans hT⟩) Set.Subset.rfl)⟩

/-- Admissible test function $\varphi \in L^2(0, \infty; L^2(\mathbb{R}^d)) \cap
L^p(0, \infty; W^{1,p}(\mathbb{R}^d))$ with compact support in $[0, T] \times \mathbb{R}^d$. -/
def IsAdmissibleTestFun (d : ℕ) (p : ℝ≥0∞) (T : ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  MemLp φ 2 (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) ∧
    MemLp φ p (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) ∧
    (∃ g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      HasHalfSpaceWeakGrad φ g ∧
        MemLp g p (volume.restrict (Set.Ioi 0 ×ˢ Set.univ))) ∧
    HasCompactSlabSupport d T φ

theorem isAdmissibleTestFun_def (d : ℕ) (p : ℝ≥0∞) (T : ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAdmissibleTestFun d p T φ =
      (MemLp φ 2 (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) ∧
        MemLp φ p (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) ∧
        (∃ g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          HasHalfSpaceWeakGrad φ g ∧
            MemLp g p (volume.restrict (Set.Ioi 0 ×ˢ Set.univ))) ∧
        HasCompactSlabSupport d T φ) := rfl

theorem isAdmissibleTestFun_iff {d : ℕ} {p : ℝ≥0∞} {T : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsAdmissibleTestFun d p T φ ↔
      MemLp φ 2 (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) ∧
        MemLp φ p (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) ∧
        (∃ g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          HasHalfSpaceWeakGrad φ g ∧
            MemLp g p (volume.restrict (Set.Ioi 0 ×ˢ Set.univ))) ∧
        HasCompactSlabSupport d T φ := Iff.rfl

/-- Chosen spatial weak gradient of an admissible test function on
$(0, \infty) \times \mathbb{R}^d$. -/
def halfSpaceWeakGrad {d : ℕ} (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ g, HasHalfSpaceWeakGrad φ g ∧
      AEStronglyMeasurable g (volume.restrict (Set.Ioi 0 ×ˢ Set.univ))
    then h.choose else 0

theorem IsAdmissibleTestFun.memLp_two {d : ℕ} {p : ℝ≥0∞} {T : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h : IsAdmissibleTestFun d p T φ) :
    MemLp φ 2 (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) := h.1

theorem IsAdmissibleTestFun.memLp_p {d : ℕ} {p : ℝ≥0∞} {T : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h : IsAdmissibleTestFun d p T φ) :
    MemLp φ p (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) := h.2.1

theorem IsAdmissibleTestFun.hasCompactSlabSupport {d : ℕ} {p : ℝ≥0∞} {T : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h : IsAdmissibleTestFun d p T φ) :
    HasCompactSlabSupport d T φ := h.2.2.2

theorem IsAdmissibleTestFun.mono {d : ℕ} {p : ℝ≥0∞} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h : IsAdmissibleTestFun d p T₁ φ) :
    IsAdmissibleTestFun d p T₂ φ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono hT⟩

theorem IsAdmissibleTestFun.hasHalfSpaceWeakGrad {d : ℕ} {p : ℝ≥0∞} {T : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h : IsAdmissibleTestFun d p T φ) :
    HasHalfSpaceWeakGrad φ (halfSpaceWeakGrad φ) := by
  classical
  obtain ⟨g, hg, hgm⟩ := h.2.2.1
  have hex : ∃ g', HasHalfSpaceWeakGrad φ g' ∧
      AEStronglyMeasurable g' (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) :=
    ⟨g, hg, hgm.aestronglyMeasurable⟩
  rw [halfSpaceWeakGrad]
  split_ifs with h'
  · exact h'.choose_spec.1
  · exact absurd hex h'

theorem IsAdmissibleTestFun.halfSpaceWeakGrad_aestronglyMeasurable {d : ℕ} {p : ℝ≥0∞} {T : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h : IsAdmissibleTestFun d p T φ) :
    AEStronglyMeasurable (halfSpaceWeakGrad φ) (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) := by
  classical
  obtain ⟨g, hg, hgm⟩ := h.2.2.1
  have hex : ∃ g', HasHalfSpaceWeakGrad φ g' ∧
      AEStronglyMeasurable g' (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) :=
    ⟨g, hg, hgm.aestronglyMeasurable⟩
  rw [halfSpaceWeakGrad]
  split_ifs with h'
  · exact h'.choose_spec.2
  · exact absurd hex h'

theorem IsAdmissibleTestFun.halfSpaceWeakGrad_memLp_p {d : ℕ} {p : ℝ≥0∞} {T : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h : IsAdmissibleTestFun d p T φ) :
    MemLp (halfSpaceWeakGrad φ) p (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) := by
  obtain ⟨g, hg, hgm⟩ := h.2.2.1
  have hae := h.hasHalfSpaceWeakGrad.ae_eq hg h.halfSpaceWeakGrad_aestronglyMeasurable
    hgm.aestronglyMeasurable
  exact hgm.ae_eq hae.symm

theorem IsAdmissibleTestFun.eq_zero_of_notMem_closedBall {d : ℕ} {p : ℝ≥0∞} {T : ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h : IsAdmissibleTestFun d p T φ) :
    ∃ R > 0, ∀ t ≥ 0, ∀ x, φ (t, x) ≠ 0 → t ≤ T ∧ ‖x‖ ≤ R :=
  hasCompactSlabSupport_iff_exists_radius.mp h.hasCompactSlabSupport

end FunctionSpaces

section WeakSolutions

/-- Carathéodory weak solution on $(0, T)$ (Definition 3.1 with Remark 1.3 operator $A$). -/
def IsCaratheodoryWeakSolutionOn (d : ℕ) (p q γ : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (T : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContTimeL2Loc d T u ∧
    MemLocalSpaceTimeLp d (ENNReal.ofReal (2 * q)) T u ∧
    MemLpTimeW1pLoc d (ENNReal.ofReal p) T u ∧
    MemW12TimeL2Loc d T u ∧
    (∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z) ∧
    ((fun x ↦ u (0, x)) =ᵐ[volume] u₀) ∧
    ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsAdmissibleTestFun d (ENNReal.ofReal p) T φ →
      Real.Gamma (1 - γ) *
          ∫ z in spaceTimeSlab d T,
            MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
              φ z ∂volume =
        ∫ z in spaceTimeSlab d T,
            inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (halfSpaceWeakGrad φ z) ∂volume +
          ∫ z in spaceTimeSlab d T, slabWeakTimeDeriv T u z * φ z ∂volume

theorem isCaratheodoryWeakSolutionOn_def (d : ℕ) (p q γ : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (T : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsCaratheodoryWeakSolutionOn d p q γ A T u₀ u =
      (ContTimeL2Loc d T u ∧
        MemLocalSpaceTimeLp d (ENNReal.ofReal (2 * q)) T u ∧
        MemLpTimeW1pLoc d (ENNReal.ofReal p) T u ∧
        MemW12TimeL2Loc d T u ∧
        (∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z) ∧
        ((fun x ↦ u (0, x)) =ᵐ[volume] u₀) ∧
        ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
          IsAdmissibleTestFun d (ENNReal.ofReal p) T φ →
          Real.Gamma (1 - γ) *
              ∫ z in spaceTimeSlab d T,
                MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
                  φ z ∂volume =
            ∫ z in spaceTimeSlab d T,
                inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (halfSpaceWeakGrad φ z) ∂volume +
              ∫ z in spaceTimeSlab d T, slabWeakTimeDeriv T u z * φ z ∂volume) := rfl

theorem isCaratheodoryWeakSolutionOn_iff {d : ℕ} {p q γ : ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {T : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsCaratheodoryWeakSolutionOn d p q γ A T u₀ u ↔
      ContTimeL2Loc d T u ∧
        MemLocalSpaceTimeLp d (ENNReal.ofReal (2 * q)) T u ∧
        MemLpTimeW1pLoc d (ENNReal.ofReal p) T u ∧
        MemW12TimeL2Loc d T u ∧
        (∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z) ∧
        ((fun x ↦ u (0, x)) =ᵐ[volume] u₀) ∧
        ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
          IsAdmissibleTestFun d (ENNReal.ofReal p) T φ →
          Real.Gamma (1 - γ) *
              ∫ z in spaceTimeSlab d T,
                MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
                  φ z ∂volume =
            ∫ z in spaceTimeSlab d T,
                inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (halfSpaceWeakGrad φ z) ∂volume +
              ∫ z in spaceTimeSlab d T, slabWeakTimeDeriv T u z * φ z ∂volume := Iff.rfl

/-- Weak solution of the $p$-Laplacian problem (1.1) on $(0, T)$ (Definition 3.1). -/
def IsWeakSolutionOn (d : ℕ) (p q γ T : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsCaratheodoryWeakSolutionOn d p q γ (fun _ _ _ w ↦ pLaplacianFlux p w) T u₀ u

theorem isWeakSolutionOn_def (d : ℕ) (p q γ T : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsWeakSolutionOn d p q γ T u₀ u =
      IsCaratheodoryWeakSolutionOn d p q γ (fun _ _ _ w ↦ pLaplacianFlux p w) T u₀ u := rfl

theorem isWeakSolutionOn_iff_caratheodory {d : ℕ} {p q γ T : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsWeakSolutionOn d p q γ T u₀ u ↔
      IsCaratheodoryWeakSolutionOn d p q γ (fun _ _ _ w ↦ pLaplacianFlux p w) T u₀ u := Iff.rfl

theorem isWeakSolutionOn_iff {d : ℕ} {p q γ T : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsWeakSolutionOn d p q γ T u₀ u ↔
      ContTimeL2Loc d T u ∧
        MemLocalSpaceTimeLp d (ENNReal.ofReal (2 * q)) T u ∧
        MemLpTimeW1pLoc d (ENNReal.ofReal p) T u ∧
        MemW12TimeL2Loc d T u ∧
        (∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z) ∧
        ((fun x ↦ u (0, x)) =ᵐ[volume] u₀) ∧
        ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
          IsAdmissibleTestFun d (ENNReal.ofReal p) T φ →
          Real.Gamma (1 - γ) *
              ∫ z in spaceTimeSlab d T,
                MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
                  φ z ∂volume =
            ∫ z in spaceTimeSlab d T,
                inner ℝ (pLaplacianFlux p (slabWeakGrad T u z)) (halfSpaceWeakGrad φ z) ∂volume +
              ∫ z in spaceTimeSlab d T, slabWeakTimeDeriv T u z * φ z ∂volume := Iff.rfl

/-- Global Carathéodory weak solution on $(0, \infty) \times \mathbb{R}^d$. -/
def IsGlobalCaratheodoryWeakSolution (d : ℕ) (p q γ : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ T > 0, IsCaratheodoryWeakSolutionOn d p q γ A T u₀ u

theorem isGlobalCaratheodoryWeakSolution_def (d : ℕ) (p q γ : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsGlobalCaratheodoryWeakSolution d p q γ A u₀ u =
      (∀ T > 0, IsCaratheodoryWeakSolutionOn d p q γ A T u₀ u) := rfl

theorem isGlobalCaratheodoryWeakSolution_iff {d : ℕ} {p q γ : ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsGlobalCaratheodoryWeakSolution d p q γ A u₀ u ↔
      ∀ T > 0, IsCaratheodoryWeakSolutionOn d p q γ A T u₀ u := Iff.rfl

/-- Global weak solution of the $p$-Laplacian problem (1.1). -/
def IsGlobalWeakSolution (d : ℕ) (p q γ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ T > 0, IsWeakSolutionOn d p q γ T u₀ u

theorem isGlobalWeakSolution_def (d : ℕ) (p q γ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsGlobalWeakSolution d p q γ u₀ u = (∀ T > 0, IsWeakSolutionOn d p q γ T u₀ u) := rfl

theorem isGlobalWeakSolution_iff {d : ℕ} {p q γ : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsGlobalWeakSolution d p q γ u₀ u ↔ ∀ T > 0, IsWeakSolutionOn d p q γ T u₀ u := Iff.rfl

theorem isGlobalWeakSolution_iff_caratheodory {d : ℕ} {p q γ : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsGlobalWeakSolution d p q γ u₀ u ↔
      IsGlobalCaratheodoryWeakSolution d p q γ (fun _ _ _ w ↦ pLaplacianFlux p w) u₀ u :=
  Iff.rfl

/-- Weak lifespan $T_w(u)$ (Definition 3.1). -/
def weakLifespan (d : ℕ) (p q γ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨆ (T : ℝ) (_ : 0 < T) (_ : IsWeakSolutionOn d p q γ T u₀ u), ENNReal.ofReal T

theorem weakLifespan_def (d : ℕ) (p q γ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    weakLifespan d p q γ u₀ u =
      ⨆ (T : ℝ) (_ : 0 < T) (_ : IsWeakSolutionOn d p q γ T u₀ u), ENNReal.ofReal T := rfl

end WeakSolutions

end Papers.arxiv_2110_00729

end
