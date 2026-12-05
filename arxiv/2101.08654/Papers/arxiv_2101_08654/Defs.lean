module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, Péter Maga, "Generic power
   series on subsets of the unit disk", arXiv:2101.08654, https://arxiv.org/abs/2101.08654.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.NaturalBoundary
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.GDelta.Basic
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Basic

import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Definitions and Analytic Foundations for Generic Power Series

Foundational definitions, notation, and basic analytic/topological lemmas for
arXiv:2101.08654 (*Generic power series on subsets of the unit disk*, Sections 1--2).

## Main declarations

* `Papers.arxiv_2101_08654.unitDisk`, `Papers.arxiv_2101_08654.unitDiskOpen`,
  `Papers.arxiv_2101_08654.unitCircle`: the open unit disk $D$, its `Opens ℂ` bundle, and its
  boundary $S = \partial D$.
* `Papers.arxiv_2101_08654.coeffSeries`, `Papers.arxiv_2101_08654.powerSeriesEval`: the
  formal power series and pointwise sum $f_{\bm{\lambda}}(z) = \sum_{n=0}^{\infty} \lambda_n z^n$.
* `Papers.arxiv_2101_08654.baireSpace_pi_of_isGδ`: Alexandrov's theorem specialization showing
  `BaireSpace (ℕ → Λ)` whenever `Λ : Set ℂ` is $G_\delta$.
* `Papers.arxiv_2101_08654.analyticOnNhd_powerSeriesEval`,
  `Papers.arxiv_2101_08654.isOpen_image_of_dense`: analyticity on $D$ and openness of dense
  images via the open mapping theorem.
* `Papers.arxiv_2101_08654.zeroOneFinSums`, `Papers.arxiv_2101_08654.IsEpsNet`,
  `Papers.arxiv_2101_08654.eChar`, `Papers.arxiv_2101_08654.IsRealLine`,
  `Papers.arxiv_2101_08654.IsClosedRealHalfPlane`, `Papers.arxiv_2101_08654.originHalfPlane`:
  the sets $\{0, 1\}_N[\zeta]$, $\varepsilon$-nets, $e(x) = e^{2\pi i x}$, real lines, closed
  real half-planes, and half-planes bounded by lines through the origin.
-/

public section

namespace Papers.arxiv_2101_08654

open Bornology Filter Metric Set Topology
open scoped ComplexConjugate ENNReal PowerSeries

/-! ### Disks, circles, and power series -/

/-- The open unit disk $D = \{z \in \mathbb{C} : |z| < 1\}$. -/
noncomputable def unitDisk : Set ℂ := Metric.ball 0 1

/-- The open unit disk as an element of `TopologicalSpace.Opens ℂ`. -/
noncomputable def unitDiskOpen : TopologicalSpace.Opens ℂ := ⟨unitDisk, Metric.isOpen_ball⟩

/-- The unit circle $S = \{z \in \mathbb{C} : |z| = 1\}$. -/
noncomputable def unitCircle : Set ℂ := Metric.sphere 0 1

lemma unitDisk_def : unitDisk = Metric.ball (0 : ℂ) 1 := by rfl

@[simp]
lemma coe_unitDiskOpen : (unitDiskOpen : Set ℂ) = unitDisk := by rfl

lemma unitCircle_def : unitCircle = Metric.sphere (0 : ℂ) 1 := by rfl

@[simp, grind =]
lemma mem_unitDisk_iff {z : ℂ} : z ∈ unitDisk ↔ ‖z‖ < 1 := by
  simp [unitDisk_def]

@[simp, grind =]
lemma mem_unitDiskOpen_iff {z : ℂ} : z ∈ unitDiskOpen ↔ ‖z‖ < 1 := by
  simp [unitDiskOpen, unitDisk_def]

@[simp, grind =]
lemma mem_unitCircle_iff {z : ℂ} : z ∈ unitCircle ↔ ‖z‖ = 1 := by
  simp [unitCircle_def]

/-- If `U ⊆ unitDisk` and `ζ ∈ unitCircle`, then `ζ ∈ closure U` if and only if `ζ` is an
accumulation point of `U`. -/
theorem mem_closure_iff_accPt_of_subset_unitDisk {U : Set ℂ} (hU : U ⊆ unitDisk) {ζ : ℂ}
    (hζ : ζ ∈ unitCircle) : ζ ∈ closure U ↔ AccPt ζ (𝓟 U) := by
  have hζU : ζ ∉ U := fun h ↦ by
    have h1 := mem_unitDisk_iff.mp (hU h)
    have h2 := mem_unitCircle_iff.mp hζ
    linarith
  rw [accPt_iff_frequently, mem_closure_iff_frequently]
  constructor
  · intro h
    exact h.mono fun y hy ↦ ⟨fun hye ↦ hζU (hye ▸ hy), hy⟩
  · intro h
    exact h.mono fun y hy ↦ hy.2

/-- Alexandrov's theorem specialization: if `Λ ⊆ ℂ` is a $G_\delta$ set, then the countable
product `ℕ → Λ` (with the product of the subspace topology) is a Baire space. -/
theorem baireSpace_pi_of_isGδ {Λ : Set ℂ} (hΛ : IsGδ Λ) : BaireSpace (ℕ → Λ) := by
  have : TopologicalSpace.IsCompletelyMetrizableSpace Λ := hΛ.isCompletelyMetrizableSpace
  infer_instance

/-- The formal complex power series associated to a coefficient sequence `a : ℕ → Λ`. -/
noncomputable def coeffSeries (Λ : Set ℂ) (a : ℕ → Λ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (a n : ℂ)

@[simp]
lemma coeff_coeffSeries (Λ : Set ℂ) (a : ℕ → Λ) (n : ℕ) :
    PowerSeries.coeff n (coeffSeries Λ a) = (a n : ℂ) := by
  simp [coeffSeries]

/-- Pointwise evaluation $f_{\bm{\lambda}}(z) = \sum_{n=0}^{\infty} \lambda_n z^n$. -/
noncomputable def powerSeriesEval {Λ : Set ℂ} (a : ℕ → Λ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (a n : ℂ) * z ^ n

lemma powerSeriesEval_def {Λ : Set ℂ} (a : ℕ → Λ) (z : ℂ) :
    powerSeriesEval a z = ∑' n : ℕ, (a n : ℂ) * z ^ n := by rfl

lemma powerSeriesEval_eq_evalSeries {Λ : Set ℂ} (a : ℕ → Λ) (z : ℂ) :
    powerSeriesEval a z = (coeffSeries Λ a).evalSeries z := by
  simp [powerSeriesEval_def, PowerSeries.evalSeries_def]

/-- Every bounded subset `Λ ⊆ ℂ` admits a finite norm upper bound `M ≥ 0`. -/
lemma exists_norm_le_of_isBounded {Λ : Set ℂ} (hΛ : Bornology.IsBounded Λ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Λ, ‖x‖ ≤ M := by
  obtain ⟨R, hR⟩ := hΛ.subset_closedBall (0 : ℂ)
  refine ⟨max R 0, le_max_right R 0, fun x hx ↦ ?_⟩
  have h := mem_closedBall_zero_iff.mp (hR hx)
  exact h.trans (le_max_left R 0)

/-- Summability of `powerSeriesEval a z` inside the open unit disk when `Λ` is bounded. -/
theorem summable_powerSeriesEval {Λ : Set ℂ} (hΛ : Bornology.IsBounded Λ) (a : ℕ → Λ)
    {z : ℂ} (hz : z ∈ unitDisk) : Summable fun n : ℕ ↦ (a n : ℂ) * z ^ n := by
  obtain ⟨M, _, hbd⟩ := exists_norm_le_of_isBounded hΛ
  have hz1 : ‖z‖ < 1 := mem_unitDisk_iff.mp hz
  have hgeom : Summable fun n : ℕ ↦ M * ‖z‖ ^ n :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left M
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hbd (a n) (a n).2) (pow_nonneg (norm_nonneg z) n)

/-- Norm bound on the tail of `powerSeriesEval a z` from index `N + 1` onward. -/
theorem norm_tsum_tail_powerSeriesEval_le {Λ : Set ℂ} {M : ℝ}
    (hbd : ∀ x ∈ Λ, ‖x‖ ≤ M) (a : ℕ → Λ) {z : ℂ} (hz : z ∈ unitDisk) (N : ℕ) :
    ‖∑' n : ℕ, (a (n + (N + 1)) : ℂ) * z ^ (n + (N + 1))‖ ≤
      M * ‖z‖ ^ (N + 1) / (1 - ‖z‖) := by
  have hz1 : ‖z‖ < 1 := mem_unitDisk_iff.mp hz
  have hgeom : Summable fun n : ℕ ↦ M * ‖z‖ ^ (n + (N + 1)) := by
    have hg := (summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left (M * ‖z‖ ^ (N + 1))
    refine hg.congr fun n ↦ ?_
    rw [pow_add]
    ring
  have hterm : ∀ n : ℕ, ‖(a (n + (N + 1)) : ℂ) * z ^ (n + (N + 1))‖ ≤
      M * ‖z‖ ^ (n + (N + 1)) := fun n ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hbd (a (n + (N + 1))) (a _).2)
      (pow_nonneg (norm_nonneg z) _)
  have hs : Summable fun n : ℕ ↦ (a (n + (N + 1)) : ℂ) * z ^ (n + (N + 1)) :=
    Summable.of_norm_bounded hgeom hterm
  have hsum := norm_tsum_le_tsum_norm hs.norm
  refine hsum.trans ((Summable.tsum_le_tsum hterm hs.norm hgeom).trans_eq ?_)
  have heq : (fun n : ℕ ↦ M * ‖z‖ ^ (n + (N + 1))) =
      fun n : ℕ ↦ (M * ‖z‖ ^ (N + 1)) * ‖z‖ ^ n := by
    funext n
    rw [pow_add]
    ring
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg z) hz1, div_eq_mul_inv]

/-- Uniform tail cutoff for bounded coefficient sets `Λ` at any `z ∈ unitDisk`. -/
theorem exists_nat_tail_norm_lt {Λ : Set ℂ} (hΛ : Bornology.IsBounded Λ) {z : ℂ}
    (hz : z ∈ unitDisk) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ a : ℕ → Λ,
      ‖∑' n : ℕ, (a (n + (N + 1)) : ℂ) * z ^ (n + (N + 1))‖ < ε := by
  obtain ⟨M, _, hbd⟩ := exists_norm_le_of_isBounded hΛ
  have hz1 : ‖z‖ < 1 := mem_unitDisk_iff.mp hz
  have htend : Tendsto (fun N : ℕ ↦ M * ‖z‖ ^ (N + 1) / (1 - ‖z‖)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ ‖z‖ ^ (N + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz1).comp (tendsto_add_atTop_nat 1)
    simpa [zero_mul, zero_div] using (h0.const_mul M).div_const (1 - ‖z‖)
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  exact ⟨N, fun a ↦ (norm_tsum_tail_powerSeriesEval_le hbd a hz N).trans_lt hN⟩

/-- Splitting `powerSeriesEval a z` into its partial sum of length `N + 1` and the tail. -/
theorem powerSeriesEval_split {Λ : Set ℂ} (hΛ : Bornology.IsBounded Λ) (a : ℕ → Λ)
    {z : ℂ} (hz : z ∈ unitDisk) (N : ℕ) :
    powerSeriesEval a z =
      (∑ n ∈ Finset.range (N + 1), (a n : ℂ) * z ^ n) +
        ∑' n : ℕ, (a (n + (N + 1)) : ℂ) * z ^ (n + (N + 1)) := by
  rw [powerSeriesEval_def, (summable_powerSeriesEval hΛ a hz).sum_add_tsum_nat_add (N + 1)]

/-- On `unitDisk`, `powerSeriesEval a` agrees with `FormalMultilinearSeries.ofScalars`. -/
theorem hasFPowerSeriesOnBall_powerSeriesEval {Λ : Set ℂ} (hΛ : Bornology.IsBounded Λ)
    (a : ℕ → Λ) :
    HasFPowerSeriesOnBall (powerSeriesEval a)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (a n : ℂ)) 0 1 := by
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (a n : ℂ)).radius := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    obtain ⟨x, hxr, hx1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
    have hxnorm : ‖((x : ℝ) : ℂ)‖ = (x : ℝ) := by simp
    have hsum : Summable fun n : ℕ ↦ (a n : ℂ) * ((x : ℝ) : ℂ) ^ n := by
      apply summable_powerSeriesEval hΛ a
      rw [mem_unitDisk_iff, hxnorm]
      exact_mod_cast hx1
    have hbd : ∀ n, ‖(a n : ℂ)‖ * (x : ℝ) ^ n ≤ ‖(a n : ℂ) * ((x : ℝ) : ℂ) ^ n‖ := fun n ↦ by
      rw [norm_mul, norm_pow, hxnorm]
    have hle : (x : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (a n : ℂ)).radius :=
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (a n : ℂ)).le_radius_of_summable_norm (by
        simpa [FormalMultilinearSeries.ofScalars_norm] using
          Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbd hsum.norm)
    exact hxr.le.trans hle
  have hball := (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (a n : ℂ)).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le hrad)
  refine (hball.mono zero_lt_one hrad).congr fun z _ ↦ ?_
  rw [powerSeriesEval_def]
  simp only [FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq]
  refine tsum_congr fun n ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- For bounded `Λ`, `powerSeriesEval a` is analytic on `unitDisk`. -/
theorem analyticOnNhd_powerSeriesEval {Λ : Set ℂ} (hΛ : Bornology.IsBounded Λ) (a : ℕ → Λ) :
    AnalyticOnNhd ℂ (powerSeriesEval a) unitDisk := by
  have heq : unitDisk = Metric.eball (0 : ℂ) 1 := by
    ext z
    simp only [unitDisk_def, Metric.mem_ball, Metric.mem_eball, dist_zero_right, edist_zero_right,
      eNorm_eq_nnNorm]
    exact_mod_cast Iff.rfl
  rw [heq]
  exact (hasFPowerSeriesOnBall_powerSeriesEval hΛ a).analyticOnNhd

/-- For bounded `Λ`, `powerSeriesEval a` is continuous on `unitDisk`. -/
theorem continuousOn_powerSeriesEval {Λ : Set ℂ} (hΛ : Bornology.IsBounded Λ) (a : ℕ → Λ) :
    ContinuousOn (powerSeriesEval a) unitDisk :=
  (analyticOnNhd_powerSeriesEval hΛ a).continuousOn

/-- Whenever `powerSeriesEval a '' U` is dense in `ℂ` for an open set `U ⊆ unitDisk`,
the image `powerSeriesEval a '' U` is also open in `ℂ` (by the open mapping theorem). -/
theorem isOpen_image_of_dense {Λ : Set ℂ} (hΛ : Bornology.IsBounded Λ) (a : ℕ → Λ)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_sub : U ⊆ unitDisk)
    (hdense : Dense (powerSeriesEval a '' U)) : IsOpen (powerSeriesEval a '' U) := by
  have han : AnalyticOnNhd ℂ (powerSeriesEval a) unitDisk := analyticOnNhd_powerSeriesEval hΛ a
  have hpre : IsPreconnected unitDisk := by
    rw [unitDisk_def]
    exact (convex_ball (0 : ℂ) 1).isPreconnected
  rcases han.is_constant_or_isOpen hpre with ⟨w, hw⟩ | hopen
  · have hsub : powerSeriesEval a '' U ⊆ {w} := by
      rintro _ ⟨z, hzU, rfl⟩
      exact hw z (hU_sub hzU)
    have hcl : (Set.univ : Set ℂ) ⊆ {w} := by
      rw [← hdense.closure_eq]
      exact closure_minimal hsub isClosed_singleton
    exfalso
    have : (w + 1 : ℂ) ∈ ({w} : Set ℂ) := hcl (mem_univ _)
    simp at this
  · exact hopen U hU_sub hU_open

/-! ### Nets, characters, lines, and half-planes -/

/-- The set $\{0, 1\}_N[\zeta]$ of finite sums $\sum_{j \in s} \zeta^j$ with
$s \subseteq \mathbb{N}_{\ge N}$. -/
def zeroOneFinSums (N : ℕ) (ζ : ℂ) : Set ℂ :=
  {z : ℂ | ∃ s : Finset ℕ, (∀ j ∈ s, N ≤ j) ∧ z = ∑ j ∈ s, ζ ^ j}

lemma zeroOneFinSums_def (N : ℕ) (ζ : ℂ) :
    zeroOneFinSums N ζ = {z : ℂ | ∃ s : Finset ℕ, (∀ j ∈ s, N ≤ j) ∧ z = ∑ j ∈ s, ζ ^ j} := by
  rfl

@[simp, grind =]
lemma mem_zeroOneFinSums_iff {N : ℕ} {ζ z : ℂ} :
    z ∈ zeroOneFinSums N ζ ↔ ∃ s : Finset ℕ, (∀ j ∈ s, N ≤ j) ∧ z = ∑ j ∈ s, ζ ^ j :=
  Iff.rfl

/-- `A` is an `ε`-net of `B` if every `w ∈ B` has some `z ∈ A` with `‖z - w‖ < ε`. -/
def IsEpsNet (A B : Set ℂ) (ε : ℝ) : Prop :=
  ∀ w ∈ B, ∃ z ∈ A, ‖z - w‖ < ε

lemma isEpsNet_def (A B : Set ℂ) (ε : ℝ) :
    IsEpsNet A B ε = ∀ w ∈ B, ∃ z ∈ A, ‖z - w‖ < ε := by rfl

@[simp, grind =]
lemma isEpsNet_iff {A B : Set ℂ} {ε : ℝ} :
    IsEpsNet A B ε ↔ ∀ w ∈ B, ∃ z ∈ A, ‖z - w‖ < ε := Iff.rfl

/-- `A` is dense in `ℂ` iff it is an `ε`-net of `ℂ` for every `ε > 0`. -/
theorem dense_iff_forall_isEpsNet {A : Set ℂ} :
    Dense A ↔ ∀ ε > 0, IsEpsNet A Set.univ ε := by
  rw [Metric.dense_iff]
  simp only [IsEpsNet, mem_univ, true_implies]
  constructor
  · intro h ε hε w
    obtain ⟨z, hzw, hzA⟩ := h w ε hε
    exact ⟨z, hzA, by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hzw⟩
  · intro h w ε hε
    obtain ⟨z, hzA, hzw⟩ := h ε hε w
    exact ⟨z, by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hzw, hzA⟩

/-- The exponential character $e(z) = e^{2\pi i z}$. -/
noncomputable def eChar (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * z)

lemma eChar_def (z : ℂ) : eChar z = Complex.exp (2 * Real.pi * Complex.I * z) := by rfl

@[simp]
lemma eChar_add (z w : ℂ) : eChar (z + w) = eChar z * eChar w := by
  simp only [eChar_def, mul_add, Complex.exp_add]

@[simp]
lemma eChar_zero : eChar 0 = 1 := by
  simp [eChar_def]

lemma eChar_real_mem_unitCircle (x : ℝ) : eChar x ∈ unitCircle := by
  rw [mem_unitCircle_iff, eChar_def, show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
    ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma eChar_int (k : ℤ) : eChar k = 1 := by
  rw [eChar_def, show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) =
    (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma eChar_nat (n : ℕ) : eChar n = 1 := by
  simpa using eChar_int n

/-- A real line in `ℂ` is a 1-dimensional real affine subspace of `ℂ`. -/
def IsRealLine (L : Set ℂ) : Prop :=
  ∃ S : AffineSubspace ℝ ℂ, Module.finrank ℝ S.direction = 1 ∧ (S : Set ℂ) = L

lemma isRealLine_def (L : Set ℂ) :
    IsRealLine L =
      ∃ S : AffineSubspace ℝ ℂ, Module.finrank ℝ S.direction = 1 ∧ (S : Set ℂ) = L := by
  rfl

/-- A closed real half-plane in `ℂ` is the closure of a connected component of the complement
of a real line. -/
def IsClosedRealHalfPlane (H : Set ℂ) : Prop :=
  ∃ (S : AffineSubspace ℝ ℂ) (x : ℂ),
    Module.finrank ℝ S.direction = 1 ∧ x ∉ (S : Set ℂ) ∧
      H = closure (connectedComponentIn (S : Set ℂ)ᶜ x)

lemma isClosedRealHalfPlane_def (H : Set ℂ) :
    IsClosedRealHalfPlane H =
      ∃ (S : AffineSubspace ℝ ℂ) (x : ℂ),
        Module.finrank ℝ S.direction = 1 ∧ x ∉ (S : Set ℂ) ∧
          H = closure (connectedComponentIn (S : Set ℂ)ᶜ x) := by rfl

/-- The closed real half-plane $\{z : \alpha \le \arg z \le \alpha + \pi\}$ bounded by a line
through the origin. -/
noncomputable def originHalfPlane (α : ℝ) : Set ℂ :=
  {z : ℂ | ∃ r : ℝ, 0 ≤ r ∧ ∃ θ ∈ Set.Icc α (α + Real.pi),
    z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)}

lemma originHalfPlane_def (α : ℝ) :
    originHalfPlane α =
      {z : ℂ | ∃ r : ℝ, 0 ≤ r ∧ ∃ θ ∈ Set.Icc α (α + Real.pi),
        z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)} := by rfl

@[simp, grind =]
lemma mem_originHalfPlane_iff {α : ℝ} {z : ℂ} :
    z ∈ originHalfPlane α ↔
      ∃ r : ℝ, 0 ≤ r ∧ ∃ θ ∈ Set.Icc α (α + Real.pi),
        z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := Iff.rfl

lemma zero_mem_originHalfPlane (α : ℝ) : (0 : ℂ) ∈ originHalfPlane α :=
  ⟨0, le_rfl, α, ⟨le_rfl, by linarith [Real.pi_pos]⟩, by simp⟩

end Papers.arxiv_2101_08654
