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

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Convex.PartitionOfUnity

/-!
# Preliminary Results for F-Admissible Spaces

This module formalizes the foundational definitions and first half of Section 2 from Maciej
Ciesielski and Grzegorz Lewicki, *"Admissibility of Frechet spaces"* (`arXiv:2112.00349v1`), in
standard Lean axioms; the conditional averaging projections $P_K$ and their approximation
properties are formalized in `Papers/arxiv_2112_00349/PartitionProjections.lean`.

We formalize Klee admissibility for subsets and topological vector spaces together with Nagumo's
admissibility theorem for normed spaces, $F$-norms and their associated metrizable topological
vector spaces, $F$-admissible function spaces inside $L_0(T, W)$ (`T →ₘ[μ] W`), Egorov's theorem
for $\mu$-a.e. convergent and $\mu$-a.e. Cauchy sequences, and finite measurable $\mu$-partitions
with their refinement preorder and common refinements.

## Main declarations

* `Papers.arxiv_2112_00349.IsAdmissibleSubset`, `Papers.arxiv_2112_00349.IsAdmissibleSpace`:
  Klee admissibility of subsets and topological vector spaces.
* `Papers.arxiv_2112_00349.isAdmissibleSpace_of_normedSpace`: every normed space over an
  `RCLike` scalar field is admissible.
* `Papers.arxiv_2112_00349.FNorm`, `Papers.arxiv_2112_00349.WithFNorm`,
  `Papers.arxiv_2112_00349.IsFrechetFSpace`: $F$-norms, the associated metric topological
  vector space carrier, and completeness predicate.
* `Papers.arxiv_2112_00349.aeIndicator`, `Papers.arxiv_2112_00349.simpleFiniteSupport`,
  `Papers.arxiv_2112_00349.boundedSimple`, `Papers.arxiv_2112_00349.IsFAdmissible`:
  vector-valued measurable indicators, simple functions of finite-measure support $S_F$,
  bounded simple functions $W^M$, and $F$-admissible spaces inside `T →ₘ[μ] W`.
* `Papers.arxiv_2112_00349.egorov_ae_tendsto`, `Papers.arxiv_2112_00349.egorov_ae_cauchy`:
  Egorov theorems for $\mu$-a.e. convergent and $\mu$-a.e. Cauchy sequences in `T →ₘ[μ] W`.
* `Papers.arxiv_2112_00349.MeasurablePartition`,
  `Papers.arxiv_2112_00349.MeasurablePartition.commonRefinement`,
  `Papers.arxiv_2112_00349.exists_monotone_commonRefinement_seq`: finite measurable
  $\mu$-partitions, refinement preorder, and monotone common-refinement sequences.

## Source correspondence

* Section 1, Definition 1.1 (Klee admissibility, `main.tex:88-96`) -> `IsAdmissibleSubset`,
  `IsAdmissibleSpace`, `isAdmissibleSpace_of_normedSpace`
* Section 2, Definition 2.1 (`main.tex:99-110`) -> `FNorm`, `WithFNorm`, `IsFrechetFSpace`
* Section 2, Definition 2.2 (`main.tex:111-116`) -> `MeasureTheory.AEEqFun`, `aeIndicator`
* Section 2, Definition 2.3 (`main.tex:117-139`) -> `simpleFiniteSupport`, `IsFAdmissible`
* Section 2, Lemma 2.4 (`main.tex:141-171`) -> `egorov_ae_cauchy`
* Section 2, Lemma 2.5 (`main.tex:173-181`) -> `egorov_ae_tendsto`
* Section 2, Definition 2.11 (`main.tex:335-344`) -> `MeasurablePartition`,
  `instLEMeasurablePartition`, `MeasurablePartition.le_iff_ae_biUnion`
* Section 2, Lemma 2.13 (`main.tex:369-380`) -> `MeasurablePartition.commonRefinement`,
  `exists_monotone_commonRefinement_seq`

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2112_00349

/-! ### Klee Admissibility and Normed Spaces -/

/-- A subset `Z` of a topological module `E` over `𝕜` is Klee admissible if on every compact
subset `K ⊆ Z` and for every zero neighborhood `V` in `E`, the inclusion `K → E` can be
approximated within `V` by a continuous map `H : K → E` taking values in `Z` whose range spans a
finite-dimensional `𝕜`-submodule. -/
@[expose]
def IsAdmissibleSubset (𝕜 : Type*) [DivisionRing 𝕜] {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [Module 𝕜 E] (Z : Set E) : Prop :=
  ∀ K ⊆ Z, IsCompact K → ∀ V ∈ 𝓝 (0 : E),
    ∃ H : K → E, Continuous H ∧ Set.range H ⊆ Z ∧
      FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range H)) ∧
      ∀ x : K, (x : E) - H x ∈ V

/-- Definitional unfolding of `IsAdmissibleSubset`. -/
theorem isAdmissibleSubset_def (𝕜 : Type*) [DivisionRing 𝕜] {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [Module 𝕜 E] (Z : Set E) :
    IsAdmissibleSubset 𝕜 Z =
      ∀ K ⊆ Z, IsCompact K → ∀ V ∈ 𝓝 (0 : E),
        ∃ H : K → E, Continuous H ∧ Set.range H ⊆ Z ∧
          FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range H)) ∧
          ∀ x : K, (x : E) - H x ∈ V := by
  rfl

/-- Characterization of `IsAdmissibleSubset`. -/
@[simp, grind =]
theorem isAdmissibleSubset_iff (𝕜 : Type*) [DivisionRing 𝕜] {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [Module 𝕜 E] (Z : Set E) :
    IsAdmissibleSubset 𝕜 Z ↔
      ∀ K ⊆ Z, IsCompact K → ∀ V ∈ 𝓝 (0 : E),
        ∃ H : K → E, Continuous H ∧ Set.range H ⊆ Z ∧
          FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range H)) ∧
          ∀ x : K, (x : E) - H x ∈ V :=
  Iff.rfl

/-- Metric characterization of `IsAdmissibleSubset` in a pseudometric topological group. -/
theorem isAdmissibleSubset_iff_dist (𝕜 : Type*) [DivisionRing 𝕜] {E : Type*} [AddCommGroup E]
    [PseudoMetricSpace E] [Module 𝕜 E] (Z : Set E) :
    IsAdmissibleSubset 𝕜 Z ↔
      ∀ K ⊆ Z, IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ H : K → E, Continuous H ∧ Set.range H ⊆ Z ∧
          FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range H)) ∧
          ∀ x : K, dist ((x : E) - H x) 0 < ε := by
  constructor
  · intro hZ K hKZ hK ε hε
    obtain ⟨H, hHcont, hHrange, hHfd, hHV⟩ :=
      hZ K hKZ hK (Metric.ball 0 ε) (Metric.ball_mem_nhds 0 hε)
    exact ⟨H, hHcont, hHrange, hHfd, fun x ↦ Metric.mem_ball.mp (hHV x)⟩
  · intro hZ K hKZ hK V hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨H, hHcont, hHrange, hHfd, hHdist⟩ := hZ K hKZ hK ε hε
    exact ⟨H, hHcont, hHrange, hHfd, fun x ↦ hball (Metric.mem_ball.mpr (hHdist x))⟩

/-- A topological module `E` over `𝕜` is Klee admissible if `Set.univ : Set E` is an admissible
subset. -/
@[expose]
def IsAdmissibleSpace (𝕜 E : Type*) [DivisionRing 𝕜] [AddCommGroup E]
    [TopologicalSpace E] [Module 𝕜 E] : Prop :=
  IsAdmissibleSubset 𝕜 (Set.univ : Set E)

/-- Definitional unfolding of `IsAdmissibleSpace`. -/
theorem isAdmissibleSpace_def (𝕜 E : Type*) [DivisionRing 𝕜] [AddCommGroup E]
    [TopologicalSpace E] [Module 𝕜 E] :
    IsAdmissibleSpace 𝕜 E = IsAdmissibleSubset 𝕜 (Set.univ : Set E) := by
  rfl

/-- Characterization of `IsAdmissibleSpace` without redundant `Set.univ` inclusions. -/
@[simp, grind =]
theorem isAdmissibleSpace_iff (𝕜 E : Type*) [DivisionRing 𝕜] [AddCommGroup E]
    [TopologicalSpace E] [Module 𝕜 E] :
    IsAdmissibleSpace 𝕜 E ↔
      ∀ K : Set E, IsCompact K → ∀ V ∈ 𝓝 (0 : E),
        ∃ H : K → E, Continuous H ∧
          FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range H)) ∧
          ∀ x : K, (x : E) - H x ∈ V := by
  simp [IsAdmissibleSpace, IsAdmissibleSubset]

/-- Metric characterization of `IsAdmissibleSpace`. -/
theorem isAdmissibleSpace_iff_dist (𝕜 E : Type*) [DivisionRing 𝕜] [AddCommGroup E]
    [PseudoMetricSpace E] [Module 𝕜 E] :
    IsAdmissibleSpace 𝕜 E ↔
      ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ H : K → E, Continuous H ∧
          FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range H)) ∧
          ∀ x : K, dist ((x : E) - H x) 0 < ε := by
  rw [IsAdmissibleSpace, isAdmissibleSubset_iff_dist]
  simp

/-- Every normed vector space over `ℝ` or `ℂ` (`RCLike 𝕜`) is Klee admissible (Nagumo's theorem
for normed spaces, proved via continuous partitions of unity on compact subsets). -/
theorem isAdmissibleSpace_of_normedSpace (𝕜 W : Type*) [RCLike 𝕜]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] :
    IsAdmissibleSpace 𝕜 W := by
  rw [isAdmissibleSpace_iff_dist]
  intro K hK ε hε
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : NormedSpace ℝ W := .restrictScalars ℝ 𝕜 W
  let F : C(K, W) := ⟨fun x ↦ (x : W), continuous_subtype_val⟩
  obtain ⟨s, ρ, hρ⟩ :=
    ContinuousMap.exists_partitionOfUnity_dist_finsum_smul_le F (half_pos hε)
  let H : K → W := fun x ↦ ∑ k : s, (ρ k x : 𝕜) • (k.1 : W)
  have hH_cont : Continuous H := by
    refine continuous_finsetSum _ fun k _ ↦ ?_
    exact (RCLike.continuous_ofReal.comp (ρ k).continuous).smul continuous_const
  have h_span : Submodule.span 𝕜 (Set.range H) ≤
      Submodule.span 𝕜 ((Subtype.val : K → W) '' (s : Set K)) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨k.1, k.2, rfl⟩
  have h_fin : FiniteDimensional 𝕜
      (Submodule.span 𝕜 ((Subtype.val : K → W) '' (s : Set K))) :=
    FiniteDimensional.span_of_finite 𝕜 (s.finite_toSet.image Subtype.val)
  have hH_fd : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range H)) :=
    Submodule.finiteDimensional_of_le h_span
  refine ⟨H, hH_cont, hH_fd, fun x ↦ ?_⟩
  have hx : dist (H x) (x : W) ≤ ε / 2 := by
    have hρx := hρ x
    rw [finsum_eq_sum_of_fintype] at hρx
    simpa [H, F, RCLike.real_smul_eq_coe_mul] using hρx
  rw [dist_zero_right, ← dist_eq_norm, dist_comm]
  exact hx.trans_lt (half_lt_self hε)

/-! ### F-Norms and Associated Metric Vector Spaces -/

/-- An $F$-norm on a module `X` over `𝕜` (`ℝ` or `ℂ`) is a nonnegative functional vanishing only
at zero, invariant under unit-norm scalars, subadditive, and sequentially continuous with respect
to scalar multiplication. -/
structure FNorm (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] where
  /-- Underlying real-valued functional of the $F$-norm. -/
  toFun : X → ℝ
  /-- Nonnegativity of the $F$-norm. -/
  nonneg : ∀ x, 0 ≤ toFun x
  /-- Definiteness: the $F$-norm vanishes if and only if the vector is zero. -/
  eq_zero_iff : ∀ x, toFun x = 0 ↔ x = 0
  /-- Invariance under scalars of unit norm. -/
  map_smul_of_norm_eq_one : ∀ (a : 𝕜) (x : X), ‖a‖ = 1 → toFun (a • x) = toFun x
  /-- Triangle inequality (subadditivity). -/
  add_le : ∀ x y, toFun (x + y) ≤ toFun x + toFun y
  /-- Joint sequential continuity of scalar multiplication with respect to the $F$-norm. -/
  tendsto_smul : ∀ {x : X} {xseq : ℕ → X} {c : 𝕜} {cseq : ℕ → 𝕜},
    Tendsto (fun n ↦ toFun (xseq n - x)) atTop (𝓝 0) →
    Tendsto cseq atTop (𝓝 c) →
    Tendsto (fun n ↦ toFun (cseq n • xseq n - c • x)) atTop (𝓝 0)

instance instFunLikeFNorm {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] :
    FunLike (FNorm 𝕜 X) X ℝ where
  coe := FNorm.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace FNorm

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] (N : FNorm 𝕜 X)

/-- Extensionality for `FNorm`. -/
@[ext]
theorem ext {N₁ N₂ : FNorm 𝕜 X} (h : ∀ x, N₁ x = N₂ x) : N₁ = N₂ :=
  DFunLike.ext N₁ N₂ h

/-- Evaluation of a constructed `FNorm`. -/
@[simp, grind =]
theorem coe_mk (f : X → ℝ) (h₁ h₂ h₃ h₄ h₅) :
    ⇑(FNorm.mk (𝕜 := 𝕜) f h₁ h₂ h₃ h₄ h₅) = f :=
  rfl

/-- An $F$-norm takes nonnegative values. -/
theorem apply_nonneg (x : X) : 0 ≤ N x :=
  N.nonneg x

/-- An $F$-norm vanishes at `x` if and only if `x = 0`. -/
@[simp, grind =]
theorem map_eq_zero_iff (x : X) : N x = 0 ↔ x = 0 :=
  N.eq_zero_iff x

/-- An $F$-norm maps `0` to `0`. -/
@[simp, grind =]
theorem map_zero : N 0 = 0 :=
  (N.eq_zero_iff 0).mpr rfl

/-- An $F$-norm is strictly positive at `x` if and only if `x ≠ 0`. -/
theorem pos_iff_ne_zero (x : X) : 0 < N x ↔ x ≠ 0 := by
  change 0 < N.toFun x ↔ x ≠ 0
  rw [(N.nonneg x).lt_iff_ne, ne_comm]
  exact not_congr (N.eq_zero_iff x)

/-- Symmetry under negation: `N (-x) = N x`. -/
@[simp, grind =]
theorem map_neg (x : X) : N (-x) = N x := by
  change N.toFun (-x) = N.toFun x
  have h : (-x : X) = (-1 : 𝕜) • x := by simp
  rw [h, N.map_smul_of_norm_eq_one (-1) x (by simp)]

/-- Symmetry of differences: `N (x - y) = N (y - x)`. -/
theorem map_sub_rev (x y : X) : N (x - y) = N (y - x) := by
  rw [← N.map_neg (x - y), neg_sub]

/-- Subadditivity of `N`. -/
theorem map_add_le (x y : X) : N (x + y) ≤ N x + N y :=
  N.add_le x y

/-- Triangle inequality for differences: `N (x - z) ≤ N (x - y) + N (y - z)`. -/
theorem sub_le (x y z : X) : N (x - z) ≤ N (x - y) + N (y - z) := by
  have h : x - z = (x - y) + (y - z) := by abel
  rw [h]
  exact N.add_le _ _

/-- Subadditivity on differences: `N (x - y) ≤ N x + N y`. -/
theorem map_sub_le (x y : X) : N (x - y) ≤ N x + N y := by
  rw [sub_eq_add_neg, ← N.map_neg y]
  exact N.add_le x (-y)

/-- Reverse triangle inequality: `|N x - N y| ≤ N (x - y)`. -/
theorem abs_sub_map_le (x y : X) : |N x - N y| ≤ N (x - y) := by
  change |N.toFun x - N.toFun y| ≤ N.toFun (x - y)
  rw [abs_sub_le_iff]
  constructor
  · have h := N.add_le (x - y) y
    rw [sub_add_cancel] at h
    linarith
  · have h := N.add_le (y - x) x
    rw [sub_add_cancel] at h
    have hrev : N.toFun (y - x) = N.toFun (x - y) := N.map_sub_rev y x
    linarith

/-- Triangle inequality for finite sums. -/
theorem map_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → X) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := N.map_add_le (f a) (∑ x ∈ s, f x)
    have h2 : N (f a) + N (∑ x ∈ s, f x) ≤ N (f a) + ∑ x ∈ s, N (f x) :=
      add_le_add_right ih (N (f a))
    exact h1.trans h2

/-- Doubling bound `N ((2 : 𝕜) • x) ≤ 2 * N x`. -/
theorem map_two_smul_le (x : X) : N ((2 : 𝕜) • x) ≤ 2 * N x := by
  rw [two_smul, two_mul]
  exact N.add_le x x

/-- For fixed `x`, `c ↦ N (c • x)` tends to `0` as `c → 0` in `𝕜`. -/
theorem tendsto_scalar_smul_zero (x : X) :
    Tendsto (fun c : 𝕜 ↦ N (c • x)) (𝓝 0) (𝓝 0) := by
  rw [tendsto_nhds_iff_seq_tendsto]
  intro u hu
  have hx : Tendsto (fun _ : ℕ ↦ N.toFun (x - x)) atTop (𝓝 0) := by
    simp [sub_self, show N.toFun 0 = 0 from N.map_zero]
  have hsmul := N.tendsto_smul (xseq := fun _ ↦ x) (c := 0) hx hu
  simpa [Function.comp_def, show (⇑N : X → ℝ) = N.toFun from rfl] using hsmul

/-- For fixed `x`, `δ ↦ N ((δ : 𝕜) • x)` tends to `0` as `δ → 0` in `ℝ`. -/
theorem tendsto_const_smul_zero (x : X) :
    Tendsto (fun δ : ℝ ↦ N ((δ : 𝕜) • x)) (𝓝 0) (𝓝 0) :=
  (N.tendsto_scalar_smul_zero x).comp
    (RCLike.continuous_ofReal.tendsto' 0 0 RCLike.ofReal_zero)

end FNorm

namespace FNorm

/-- Canonical `FNorm` induced by the norm on a normed space over `𝕜`. -/
def ofNorm (𝕜 W : Type*) [RCLike 𝕜] [NormedAddCommGroup W] [NormedSpace 𝕜 W] : FNorm 𝕜 W where
  toFun := norm
  nonneg := norm_nonneg
  eq_zero_iff _ := norm_eq_zero
  map_smul_of_norm_eq_one a x ha := by rw [norm_smul, ha, one_mul]
  add_le := norm_add_le
  tendsto_smul {x xseq c cseq} hx hc := by
    rw [← tendsto_iff_norm_sub_tendsto_zero] at hx ⊢
    exact hc.smul hx

/-- Evaluation of `FNorm.ofNorm`. -/
@[simp, grind =]
theorem ofNorm_apply {𝕜 W : Type*} [RCLike 𝕜] [NormedAddCommGroup W] [NormedSpace 𝕜 W] (w : W) :
    ofNorm 𝕜 W w = ‖w‖ := by
  rfl

end FNorm

/-- Type wrapper equipping a module `X` with the metric and topological vector space structure
induced by `N : FNorm 𝕜 X`. -/
@[ext]
structure WithFNorm {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (N : FNorm 𝕜 X) where
  /-- Construct an element of `WithFNorm N` from `x : X`. -/
  ofVal ::
  /-- Underlying element of `X`. -/
  val : X

namespace WithFNorm

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] {N : FNorm 𝕜 X}

/-- Constructor alias sending `x : X` to `WithFNorm N`. -/
@[expose] def toWithFNorm (N : FNorm 𝕜 X) (x : X) : WithFNorm N :=
  ⟨x⟩

@[simp, grind =]
theorem val_toWithFNorm (N : FNorm 𝕜 X) (x : X) : (WithFNorm.toWithFNorm N x).val = x :=
  rfl

@[simp, grind =]
theorem ofVal_val (x : WithFNorm N) : ofVal x.val = x :=
  rfl

instance instAddCommGroup : AddCommGroup (WithFNorm N) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := WithFNorm.ext (add_assoc a.val b.val c.val)
  zero_add a := WithFNorm.ext (zero_add a.val)
  add_zero a := WithFNorm.ext (add_zero a.val)
  nsmul_zero a := WithFNorm.ext (zero_smul ℕ a.val)
  nsmul_succ n a := WithFNorm.ext (succ_nsmul a.val n)
  zsmul_zero' a := WithFNorm.ext (zero_smul ℤ a.val)
  zsmul_succ' n a := WithFNorm.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := WithFNorm.ext (SubNegMonoid.zsmul_neg' n a.val)
  sub_eq_add_neg a b := WithFNorm.ext (sub_eq_add_neg a.val b.val)
  neg_add_cancel a := WithFNorm.ext (neg_add_cancel a.val)
  add_comm a b := WithFNorm.ext (add_comm a.val b.val)

@[simp, grind =] theorem val_zero : (0 : WithFNorm N).val = 0 := rfl
@[simp, grind =] theorem val_add (x y : WithFNorm N) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_neg (x : WithFNorm N) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub (x y : WithFNorm N) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem ofVal_zero : (ofVal 0 : WithFNorm N) = 0 := rfl
@[simp, grind =]
theorem ofVal_add (x y : X) : (ofVal (x + y) : WithFNorm N) = ofVal x + ofVal y := rfl
@[simp, grind =] theorem ofVal_neg (x : X) : (ofVal (-x) : WithFNorm N) = -ofVal x := rfl
@[simp, grind =]
theorem ofVal_sub (x y : X) : (ofVal (x - y) : WithFNorm N) = ofVal x - ofVal y := rfl

instance instModule : Module 𝕜 (WithFNorm N) where
  smul c x := ⟨c • x.val⟩
  one_smul x := WithFNorm.ext (one_smul 𝕜 x.val)
  mul_smul a b x := WithFNorm.ext (mul_smul a b x.val)
  smul_zero a := WithFNorm.ext (smul_zero a)
  smul_add a x y := WithFNorm.ext (smul_add a x.val y.val)
  add_smul a b x := WithFNorm.ext (add_smul a b x.val)
  zero_smul x := WithFNorm.ext (zero_smul 𝕜 x.val)

@[simp, grind =] theorem val_smul (c : 𝕜) (x : WithFNorm N) : (c • x).val = c • x.val := rfl
@[simp, grind =]
theorem ofVal_smul (c : 𝕜) (x : X) : (ofVal (c • x) : WithFNorm N) = c • ofVal x := rfl

instance instModuleReal : Module ℝ (WithFNorm N) :=
  Module.compHom (WithFNorm N) (algebraMap ℝ 𝕜)

@[simp, grind =]
theorem real_smul_def (r : ℝ) (x : WithFNorm N) : r • x = (r : 𝕜) • x :=
  rfl

instance instIsScalarTowerReal : IsScalarTower ℝ 𝕜 (WithFNorm N) where
  smul_assoc r c x := WithFNorm.ext <| by
    change (r • c) • x.val = algebraMap ℝ 𝕜 r • (c • x.val)
    rw [Algebra.smul_def, mul_smul]

/-- Canonical `𝕜`-linear equivalence between `WithFNorm N` and `X`. -/
def equivVal (N : FNorm 𝕜 X) : WithFNorm N ≃ₗ[𝕜] X where
  toFun := val
  invFun := ofVal
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem equivVal_apply (x : WithFNorm N) : equivVal N x = x.val :=
  by rfl

@[simp, grind =]
theorem equivVal_symm_apply (x : X) : (equivVal N).symm x = ofVal x :=
  by rfl

instance instMetricSpace : MetricSpace (WithFNorm N) where
  dist x y := N (x.val - y.val)
  dist_self x := by simp
  dist_comm x y := N.map_sub_rev x.val y.val
  dist_triangle x y z := N.sub_le x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := WithFNorm.ext (sub_eq_zero.mp ((N.map_eq_zero_iff _).mp h))

@[simp, grind =]
theorem dist_eq (x y : WithFNorm N) : dist x y = N (x.val - y.val) :=
  rfl

@[grind =]
theorem dist_zero_right (x : WithFNorm N) : dist x 0 = N x.val := by
  rw [dist_eq x 0, val_zero, sub_zero]

@[grind =]
theorem dist_zero_left (x : WithFNorm N) : dist 0 x = N x.val := by
  rw [dist_eq 0 x, val_zero, zero_sub, N.map_neg]

/-- Sequential convergence in `WithFNorm N` is equivalent to `F`-norm convergence to zero. -/
theorem tendsto_iff_fNorm {u : ℕ → WithFNorm N} {x : WithFNorm N} :
    Tendsto u atTop (𝓝 x) ↔ Tendsto (fun n ↦ N ((u n).val - x.val)) atTop (𝓝 0) :=
  tendsto_iff_dist_tendsto_zero

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (WithFNorm N) where
  continuous_add := by
    refine SeqContinuous.continuous fun u p hu ↦ ?_
    rw [Prod.tendsto_iff] at hu
    rw [tendsto_iff_fNorm]
    have h1 := tendsto_iff_fNorm.mp hu.1
    have h2 := tendsto_iff_fNorm.mp hu.2
    refine squeeze_zero (fun _ ↦ N.apply_nonneg _) (fun n ↦ ?_)
      (by simpa using h1.add h2)
    have hsplit : ((u n).1.val + (u n).2.val) - (p.1.val + p.2.val) =
        ((u n).1.val - p.1.val) + ((u n).2.val - p.2.val) := by abel
    change N ((u n).1.val + (u n).2.val - (p.1.val + p.2.val)) ≤
      N ((u n).1.val - p.1.val) + N ((u n).2.val - p.2.val)
    rw [hsplit]
    exact N.add_le _ _
  continuous_neg := by
    refine SeqContinuous.continuous fun u x hu ↦ ?_
    rw [tendsto_iff_fNorm] at hu ⊢
    refine hu.congr fun n ↦ ?_
    have hneg : -(u n).val - -x.val = -((u n).val - x.val) := by abel
    change N ((u n).val - x.val) = N (-(u n).val - -x.val)
    rw [hneg, N.map_neg]

instance instContinuousSMul : ContinuousSMul 𝕜 (WithFNorm N) where
  continuous_smul := by
    refine SeqContinuous.continuous fun u p hu ↦ ?_
    rw [Prod.tendsto_iff] at hu
    rw [tendsto_iff_fNorm]
    exact N.tendsto_smul (tendsto_iff_fNorm.mp hu.2) hu.1

instance instContinuousSMulReal : ContinuousSMul ℝ (WithFNorm N) where
  continuous_smul := by
    change Continuous (fun p : ℝ × WithFNorm N ↦ algebraMap ℝ 𝕜 p.1 • p.2)
    have halg : Continuous (algebraMap ℝ 𝕜) := by
      simpa [RCLike.algebraMap_eq_ofReal] using RCLike.continuous_ofReal (K := 𝕜)
    exact (halg.comp continuous_fst).smul continuous_snd

end WithFNorm

/-- An $F$-space `(X, N)` is a Fréchet space if `WithFNorm N` is complete. -/
@[expose]
def IsFrechetFSpace {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (N : FNorm 𝕜 X) : Prop :=
  CompleteSpace (WithFNorm N)

/-- Definitional unfolding of `IsFrechetFSpace`. -/
theorem isFrechetFSpace_def {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (N : FNorm 𝕜 X) :
    IsFrechetFSpace N = CompleteSpace (WithFNorm N) :=
  rfl

/-- Characterization of `IsFrechetFSpace`. -/
@[simp, grind =]
theorem isFrechetFSpace_iff {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (N : FNorm 𝕜 X) :
    IsFrechetFSpace N ↔ CompleteSpace (WithFNorm N) := by
  rw [isFrechetFSpace_def N]

/-! ### Measurable Indicators, Simple Functions, and F-Admissible Spaces -/

/-- The equivalence class in `T →ₘ[μ] W` of the constant-value indicator `w · χ_A` of a
measurable set `A`. -/
noncomputable def aeIndicator {T W : Type*} [MeasurableSpace T] (μ : Measure T)
    [TopologicalSpace W] [Zero W] (A : Set T) (hA : MeasurableSet A) (w : W) :
    T →ₘ[μ] W :=
  AEEqFun.mk (A.indicator fun _ ↦ w) (aestronglyMeasurable_const.indicator hA)

/-- Definitional unfolding of `aeIndicator`. -/
theorem aeIndicator_def {T W : Type*} [MeasurableSpace T] (μ : Measure T)
    [TopologicalSpace W] [Zero W] (A : Set T) (hA : MeasurableSet A) (w : W) :
    aeIndicator μ A hA w =
      AEEqFun.mk (A.indicator fun _ ↦ w) (aestronglyMeasurable_const.indicator hA) := by
  rfl

/-- Almost-everywhere evaluation of `aeIndicator`. -/
theorem aeIndicator_coeFn {T W : Type*} [MeasurableSpace T] (μ : Measure T)
    [TopologicalSpace W] [Zero W] (A : Set T) (hA : MeasurableSet A) (w : W) :
    (aeIndicator μ A hA w : T → W) =ᵐ[μ] A.indicator fun _ ↦ w :=
  AEEqFun.coeFn_mk _ _

@[simp, grind =]
theorem aeIndicator_zero {T W : Type*} [MeasurableSpace T] (μ : Measure T)
    [TopologicalSpace W] [Zero W] (A : Set T) (hA : MeasurableSet A) :
    aeIndicator μ A hA (0 : W) = 0 := by
  classical
  apply AEEqFun.ext
  filter_upwards [aeIndicator_coeFn μ A hA (0 : W),
    AEEqFun.coeFn_zero (α := T) (β := W) (μ := μ)] with t ht h0
  rw [ht, h0, Pi.zero_apply, Set.indicator_apply]
  split_ifs <;> rfl

@[simp, grind =]
theorem aeIndicator_empty {T W : Type*} [MeasurableSpace T] (μ : Measure T)
    [TopologicalSpace W] [Zero W] (w : W) :
    aeIndicator μ ∅ MeasurableSet.empty w = 0 := by
  apply AEEqFun.ext
  filter_upwards [aeIndicator_coeFn μ ∅ MeasurableSet.empty w,
    AEEqFun.coeFn_zero (α := T) (β := W) (μ := μ)] with t ht h0
  rw [ht, h0, Set.indicator_empty, Pi.zero_apply]

theorem aeIndicator_eq_zero_of_measure_zero {T W : Type*} [MeasurableSpace T] {μ : Measure T}
    [TopologicalSpace W] [Zero W] {A : Set T} (hA : MeasurableSet A) (hμA : μ A = 0) (w : W) :
    aeIndicator μ A hA w = 0 := by
  apply AEEqFun.ext
  have hnotA : ∀ᵐ t ∂μ, t ∉ A := by simpa [ae_iff] using hμA
  filter_upwards [aeIndicator_coeFn μ A hA w,
    AEEqFun.coeFn_zero (α := T) (β := W) (μ := μ), hnotA] with t ht h0 htA
  rw [ht, h0, indicator_of_notMem htA, Pi.zero_apply]

@[simp, grind =]
theorem aeIndicator_add {T W : Type*} [MeasurableSpace T] (μ : Measure T)
    [NormedAddCommGroup W] (A : Set T) (hA : MeasurableSet A) (w₁ w₂ : W) :
    aeIndicator μ A hA (w₁ + w₂) = aeIndicator μ A hA w₁ + aeIndicator μ A hA w₂ := by
  apply AEEqFun.ext
  filter_upwards [aeIndicator_coeFn μ A hA (w₁ + w₂),
    AEEqFun.coeFn_add (aeIndicator μ A hA w₁) (aeIndicator μ A hA w₂),
    aeIndicator_coeFn μ A hA w₁, aeIndicator_coeFn μ A hA w₂] with t h12 hadd h1 h2
  rw [h12, hadd, Pi.add_apply, h1, h2]
  by_cases ht : t ∈ A <;> simp [ht]

@[simp, grind =]
theorem aeIndicator_neg {T W : Type*} [MeasurableSpace T] (μ : Measure T)
    [NormedAddCommGroup W] (A : Set T) (hA : MeasurableSet A) (w : W) :
    aeIndicator μ A hA (-w) = -aeIndicator μ A hA w := by
  apply AEEqFun.ext
  filter_upwards [aeIndicator_coeFn μ A hA (-w),
    AEEqFun.coeFn_neg (aeIndicator μ A hA w),
    aeIndicator_coeFn μ A hA w] with t hneg1 hneg2 hw
  rw [hneg1, hneg2, Pi.neg_apply, hw]
  by_cases ht : t ∈ A <;> simp [ht]

@[simp, grind =]
theorem aeIndicator_sub {T W : Type*} [MeasurableSpace T] (μ : Measure T)
    [NormedAddCommGroup W] (A : Set T) (hA : MeasurableSet A) (w₁ w₂ : W) :
    aeIndicator μ A hA (w₁ - w₂) = aeIndicator μ A hA w₁ - aeIndicator μ A hA w₂ := by
  rw [sub_eq_add_neg, aeIndicator_add, aeIndicator_neg, sub_eq_add_neg]

@[simp, grind =]
theorem aeIndicator_smul {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T] (μ : Measure T)
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] (A : Set T) (hA : MeasurableSet A)
    (c : 𝕜) (w : W) :
    aeIndicator μ A hA (c • w) = c • aeIndicator μ A hA w := by
  apply AEEqFun.ext
  filter_upwards [aeIndicator_coeFn μ A hA (c • w),
    AEEqFun.coeFn_smul c (aeIndicator μ A hA w),
    aeIndicator_coeFn μ A hA w] with t hcw hsmul hw
  rw [hcw, hsmul, Pi.smul_apply, hw]
  by_cases ht : t ∈ A <;> simp [ht]

/-- Pointwise norm of `aeIndicator` almost everywhere. -/
theorem aeIndicator_norm_ae {T W : Type*} [MeasurableSpace T] (μ : Measure T)
    [NormedAddCommGroup W] (A : Set T) (hA : MeasurableSet A) (w : W) :
    ∀ᵐ t ∂μ, ‖(aeIndicator μ A hA w : T → W) t‖ = A.indicator (fun _ ↦ ‖w‖) t := by
  filter_upwards [aeIndicator_coeFn μ A hA w] with t ht
  rw [ht, norm_indicator_eq_indicator_norm]

/-- `aeIndicator μ A hA w` vanishes in `T →ₘ[μ] W` if and only if `μ A = 0` or `w = 0`. -/
@[simp, grind =]
theorem aeIndicator_eq_zero_iff {T W : Type*} [MeasurableSpace T] (μ : Measure T)
    [NormedAddCommGroup W] {A : Set T} (hA : MeasurableSet A) (w : W) :
    aeIndicator μ A hA w = 0 ↔ μ A = 0 ∨ w = 0 := by
  constructor
  · intro h
    by_cases hw : w = 0
    · exact Or.inr hw
    · left
      have hae : A.indicator (fun _ ↦ w) =ᵐ[μ] (0 : T → W) :=
        (aeIndicator_coeFn μ A hA w).symm.trans
          (h ▸ AEEqFun.coeFn_zero (α := T) (β := W) (μ := μ))
      rw [Filter.EventuallyEq, ae_iff] at hae
      have hset : {t : T | ¬A.indicator (fun _ ↦ w) t = (0 : T → W) t} = A := by
        ext t
        by_cases ht : t ∈ A <;> simp [ht, hw]
      rwa [hset] at hae
  · rintro (hμA | rfl)
    · exact aeIndicator_eq_zero_of_measure_zero hA hμA w
    · exact aeIndicator_zero μ A hA

/-- Restriction (truncation by `χ_A`) of `f : T →ₘ[μ] W` to a measurable set `A`. -/
@[expose]
noncomputable def aeRestrictSet {T W : Type*} [MeasurableSpace T] (μ : Measure T)
    [NormedAddCommGroup W] (A : Set T) (hA : MeasurableSet A) (f : T →ₘ[μ] W) :
    T →ₘ[μ] W :=
  AEEqFun.mk (A.indicator f) (f.aestronglyMeasurable.indicator hA)

theorem aeRestrictSet_coeFn {T W : Type*} [MeasurableSpace T] (μ : Measure T)
    [NormedAddCommGroup W] (A : Set T) (hA : MeasurableSet A) (f : T →ₘ[μ] W) :
    (aeRestrictSet μ A hA f : T → W) =ᵐ[μ] A.indicator f :=
  AEEqFun.coeFn_mk _ _

theorem aeRestrictSet_add_compl {T W : Type*} [MeasurableSpace T] (μ : Measure T)
    [NormedAddCommGroup W] (A : Set T) (hA : MeasurableSet A) (f : T →ₘ[μ] W) :
    aeRestrictSet μ A hA f + aeRestrictSet μ Aᶜ hA.compl f = f := by
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_add (aeRestrictSet μ A hA f) (aeRestrictSet μ Aᶜ hA.compl f),
    aeRestrictSet_coeFn μ A hA f, aeRestrictSet_coeFn μ Aᶜ hA.compl f] with t hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2]
  exact congrFun (Set.indicator_self_add_compl A f) t

theorem aeRestrictSet_norm_le_ae {T W : Type*} [MeasurableSpace T] (μ : Measure T)
    [NormedAddCommGroup W] (A : Set T) (hA : MeasurableSet A) (f : T →ₘ[μ] W) :
    ∀ᵐ t ∂μ, ‖(aeRestrictSet μ A hA f : T → W) t‖ ≤ ‖f t‖ := by
  filter_upwards [aeRestrictSet_coeFn μ A hA f] with t ht
  rw [ht]
  exact norm_indicator_le_norm_self f t

/-- The `𝕜`-submodule $S_F \subseteq L_0(T, W)$ of simple functions whose support has finite
`μ`-measure, generated by constant indicators of finite-measure measurable sets. -/
noncomputable def simpleFiniteSupport (𝕜 : Type*) [RCLike 𝕜] {T : Type*}
    [MeasurableSpace T] (μ : Measure T) (W : Type*) [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] : Submodule 𝕜 (T →ₘ[μ] W) :=
  Submodule.span 𝕜
    {f | ∃ (A : Set T) (hA : MeasurableSet A), μ A < ⊤ ∧ ∃ w : W, f = aeIndicator μ A hA w}

/-- Definitional unfolding of `simpleFiniteSupport`. -/
theorem simpleFiniteSupport_def (𝕜 : Type*) [RCLike 𝕜] {T : Type*}
    [MeasurableSpace T] (μ : Measure T) (W : Type*) [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] :
    simpleFiniteSupport 𝕜 μ W =
      Submodule.span 𝕜
        {f | ∃ (A : Set T) (hA : MeasurableSet A), μ A < ⊤ ∧ ∃ w : W, f = aeIndicator μ A hA w} :=
  by rfl

/-- Every finite-measure constant indicator belongs to `simpleFiniteSupport 𝕜 μ W`. -/
theorem aeIndicator_mem_simpleFiniteSupport (𝕜 : Type*) [RCLike 𝕜] {T : Type*}
    [MeasurableSpace T] (μ : Measure T) (W : Type*) [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] {A : Set T} (hA : MeasurableSet A) (hμA : μ A < ⊤) (w : W) :
    aeIndicator μ A hA w ∈ simpleFiniteSupport 𝕜 μ W :=
  Submodule.subset_span ⟨A, hA, hμA, w, rfl⟩

/-- The set $W^M \subseteq S_F$ of finite-support simple functions bounded in norm $\mu$-almost
everywhere by `M`. -/
@[expose] def boundedSimple (𝕜 : Type*) [RCLike 𝕜] {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (M : ℝ) : Set (T →ₘ[μ] W) :=
  {s ∈ simpleFiniteSupport 𝕜 μ W | ∀ᵐ t ∂μ, ‖s t‖ ≤ M}

/-- Definitional unfolding of `boundedSimple`. -/
theorem boundedSimple_def (𝕜 : Type*) [RCLike 𝕜] {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W] (M : ℝ) :
    boundedSimple 𝕜 μ W M = {s ∈ simpleFiniteSupport 𝕜 μ W | ∀ᵐ t ∂μ, ‖s t‖ ≤ M} := by
  rfl

theorem mem_boundedSimple_iff {𝕜 : Type*} [RCLike 𝕜] {T : Type*} [MeasurableSpace T]
    {μ : Measure T} {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {M : ℝ} {s : T →ₘ[μ] W} :
    s ∈ boundedSimple 𝕜 μ W M ↔ s ∈ simpleFiniteSupport 𝕜 μ W ∧ ∀ᵐ t ∂μ, ‖s t‖ ≤ M :=
  Iff.rfl

/-- An $F$-space `(X, N)` of measurable `W`-valued functions (`X : Submodule 𝕜 (T →ₘ[μ] W)`) is
$F$-admissible if it contains `simpleFiniteSupport 𝕜 μ W`, is solid with monotone $F$-norm,
satisfies norm-to-$F$-norm continuity on finite-measure indicators, characterizes measure
convergence to zero via nonzero constant indicators, and satisfies dominated $\mu$-a.e.
convergence in $F$-norm. -/
structure IsFAdmissible (𝕜 : Type*) [RCLike 𝕜] {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (X : Submodule 𝕜 (T →ₘ[μ] W)) (N : FNorm 𝕜 X) : Prop where
  /-- Inclusion $S_F \subseteq X$. -/
  simple_le : simpleFiniteSupport 𝕜 μ W ≤ X
  /-- Solidity and $F$-norm monotonicity under $\mu$-a.e. pointwise norm domination. -/
  solid : ∀ {f : T →ₘ[μ] W} {g : X},
    (∀ᵐ t ∂μ, ‖f t‖ ≤ ‖(g : T →ₘ[μ] W) t‖) → ∃ hf : f ∈ X, N ⟨f, hf⟩ ≤ N g
  /-- Norm convergence to zero in `W` implies $F$-norm convergence to zero of indicators of
  finite-measure sets. -/
  tendsto_indicator_of_norm : ∀ {A : Set T} (hA : MeasurableSet A) (hμA : μ A < ⊤)
    (w : ℕ → W),
    Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 0) →
    Tendsto (fun n ↦ N ⟨aeIndicator μ A hA (w n),
      simple_le (aeIndicator_mem_simpleFiniteSupport 𝕜 μ W hA hμA (w n))⟩) atTop (𝓝 0)
  /-- Nonzero constant indicators tend to zero in $F$-norm if and only if the underlying
  measures tend to zero. -/
  tendsto_indicator_iff_measure : ∀ (A : ℕ → Set T) (hA : ∀ n, MeasurableSet (A n))
    (hμA : ∀ n, μ (A n) < ⊤) {w : W}, w ≠ 0 →
    (Tendsto (fun n ↦ N ⟨aeIndicator μ (A n) (hA n) w,
        simple_le (aeIndicator_mem_simpleFiniteSupport 𝕜 μ W (hA n) (hμA n) w)⟩)
        atTop (𝓝 0) ↔
      Tendsto (fun n ↦ μ (A n)) atTop (𝓝 0))
  /-- Dominated $\mu$-a.e. convergence in `X` implies $F$-norm convergence. -/
  tendsto_of_ae_tendsto : ∀ (f : X) (fn : ℕ → X),
    (∀ᵐ t ∂μ, Tendsto (fun n ↦ (fn n : T →ₘ[μ] W) t) atTop (𝓝 ((f : T →ₘ[μ] W) t))) →
    (∀ n, ∀ᵐ t ∂μ, ‖(fn n : T →ₘ[μ] W) t‖ ≤ ‖(f : T →ₘ[μ] W) t‖) →
    Tendsto (fun n ↦ N (fn n - f)) atTop (𝓝 0)

namespace IsFAdmissible

variable {𝕜 : Type*} [RCLike 𝕜] {T : Type*} [MeasurableSpace T] {μ : Measure T}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}

/-- Every finite-measure constant indicator belongs to an $F$-admissible subspace `X`. -/
theorem mem_of_aeIndicator (hX : IsFAdmissible 𝕜 μ W X N) {A : Set T}
    (hA : MeasurableSet A) (hμA : μ A < ⊤) (w : W) :
    aeIndicator μ A hA w ∈ X :=
  hX.simple_le (aeIndicator_mem_simpleFiniteSupport 𝕜 μ W hA hμA w)

/-- Constant indicator viewed directly as an element of `X`. -/
@[expose] noncomputable def indicatorX (hX : IsFAdmissible 𝕜 μ W X N) (A : Set T)
    (hA : MeasurableSet A) (hμA : μ A < ⊤) (w : W) : X :=
  ⟨aeIndicator μ A hA w, hX.mem_of_aeIndicator hA hμA w⟩

theorem indicatorX_def (hX : IsFAdmissible 𝕜 μ W X N) (A : Set T)
    (hA : MeasurableSet A) (hμA : μ A < ⊤) (w : W) :
    hX.indicatorX A hA hμA w = ⟨aeIndicator μ A hA w, hX.mem_of_aeIndicator hA hμA w⟩ :=
  rfl

@[simp, grind =]
theorem indicatorX_coe (hX : IsFAdmissible 𝕜 μ W X N) (A : Set T)
    (hA : MeasurableSet A) (hμA : μ A < ⊤) (w : W) :
    (hX.indicatorX A hA hμA w : T →ₘ[μ] W) = aeIndicator μ A hA w :=
  rfl

/-- Membership in `X` from $\mu$-a.e. norm domination by an element of `X`. -/
theorem mem_of_norm_le (hX : IsFAdmissible 𝕜 μ W X N) {f : T →ₘ[μ] W} {g : X}
    (h : ∀ᵐ t ∂μ, ‖f t‖ ≤ ‖(g : T →ₘ[μ] W) t‖) :
    f ∈ X :=
  (hX.solid h).1

/-- Monotonicity of `N` on `X` under $\mu$-a.e. pointwise norm domination. -/
theorem norm_le_of_ae_le (hX : IsFAdmissible 𝕜 μ W X N) {f g : X}
    (h : ∀ᵐ t ∂μ, ‖(f : T →ₘ[μ] W) t‖ ≤ ‖(g : T →ₘ[μ] W) t‖) :
    N f ≤ N g := by
  obtain ⟨hf, hle⟩ := hX.solid (f := f.1) (g := g) h
  exact hle

/-- Strict positivity of `N` on a nonzero constant indicator of a positive-measure set. -/
theorem indicatorX_pos_of_measure_pos (hX : IsFAdmissible 𝕜 μ W X N) {A : Set T}
    (hA : MeasurableSet A) (hμA_pos : 0 < μ A) (hμA_lt : μ A < ⊤) {w : W} (hw : w ≠ 0) :
    0 < N (hX.indicatorX A hA hμA_lt w) := by
  rw [N.pos_iff_ne_zero]
  intro hzero
  have hae : aeIndicator μ A hA w = 0 :=
    (hX.indicatorX_coe A hA hμA_lt w).symm.trans (congrArg Subtype.val hzero)
  rw [aeIndicator_eq_zero_iff] at hae
  exact hae.elim hμA_pos.ne' hw

/-- Uniform absolute continuity of constant-indicator $F$-norms with respect to `μ`. -/
theorem exists_delta_indicator_lt (hX : IsFAdmissible 𝕜 μ W X N) (w : W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (E : Set T) (hE : MeasurableSet E) (hμE : μ E < ⊤),
      μ E ≤ ENNReal.ofReal δ → N (hX.indicatorX E hE hμE w) < ε := by
  by_cases hw : w = 0
  · refine ⟨1, zero_lt_one, fun E hE hμE _ ↦ ?_⟩
    have h0 : hX.indicatorX E hE hμE w = 0 := by
      ext1
      simp [hw]
    simpa [h0] using hε
  · by_contra! hcontra
    have hex : ∀ n : ℕ, ∃ (E : Set T) (hE : MeasurableSet E) (hμE : μ E < ⊤),
        μ E ≤ ENNReal.ofReal (1 / (n + 1 : ℝ)) ∧ ε ≤ N (hX.indicatorX E hE hμE w) := by
      intro n
      obtain ⟨E, hE, hμE, hle, hge⟩ := hcontra (1 / (n + 1 : ℝ)) (by positivity)
      exact ⟨E, hE, hμE, hle, hge⟩
    choose E hE hμE hle hge using hex
    have hμ_tendsto : Tendsto (fun n ↦ μ (E n)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun _ ↦ by positivity) hle
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    have hN_tendsto := (hX.tendsto_indicator_iff_measure E hE hμE hw).mpr hμ_tendsto
    have hle_zero : ε ≤ 0 := by
      have hge' : ∀ n : ℕ, ε ≤ N ⟨aeIndicator μ (E n) (hE n) w,
          hX.simple_le (aeIndicator_mem_simpleFiniteSupport 𝕜 μ W (hE n) (hμE n) w)⟩ :=
        fun n ↦ hge n
      exact ge_of_tendsto hN_tendsto (Eventually.of_forall hge')
    linarith

end IsFAdmissible

/-! ### Egorov Theorems for $L_0(T, W)$ -/

/-- Egorov's theorem for a sequence in `T →ₘ[μ] W` converging $\mu$-almost everywhere on a
finite measure space: outside a measurable set of measure strictly less than `m`, convergence is
uniform everywhere. -/
theorem egorov_ae_tendsto {T W : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup W] (hμ : μ Set.univ < ⊤)
    (fn : ℕ → T →ₘ[μ] W) (f : T →ₘ[μ] W)
    (hfn : ∀ᵐ t ∂μ, Tendsto (fun n ↦ fn n t) atTop (𝓝 (f t)))
    {m : ℝ} (hm : 0 < m) :
    ∃ A : Set T, MeasurableSet A ∧ μ A < ENNReal.ofReal m ∧
      ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t ∈ Set.univ \ A, ‖fn n t - f t‖ ≤ ε := by
  have hε₀ : (0 : ℝ≥0∞) < ENNReal.ofReal (m / 2) := ENNReal.ofReal_pos.mpr (half_pos hm)
  have hlt : ENNReal.ofReal (m / 2) < ENNReal.ofReal m :=
    (ENNReal.ofReal_lt_ofReal_iff hm).mpr (half_lt_self hm)
  obtain ⟨A, -, hA_meas, hμA, hunif⟩ :=
    MeasureTheory.tendstoUniformlyOn_of_ae_tendsto
      (fun n ↦ (fn n).stronglyMeasurable) f.stronglyMeasurable MeasurableSet.univ hμ.ne
      (by filter_upwards [hfn] with t ht _ using ht) hε₀
  refine ⟨A, hA_meas, hμA.trans_lt hlt, fun ε hε ↦ ?_⟩
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hunif ε hε)
  refine ⟨n₀, fun n hn t ht ↦ ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact (hn₀ n hn t ht).le

/-- Egorov's theorem for a $\mu$-almost everywhere Cauchy sequence in `T →ₘ[μ] W` with values in
a Banach space `W` on a finite measure space. -/
theorem egorov_ae_cauchy {T W : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup W] [CompleteSpace W] (hμ : μ Set.univ < ⊤)
    (fn : ℕ → T →ₘ[μ] W)
    (hcauchy : ∀ᵐ t ∂μ, CauchySeq (fun n ↦ fn n t))
    {m : ℝ} (hm : 0 < m) :
    ∃ A : Set T, MeasurableSet A ∧ μ A < ENNReal.ofReal m ∧
      ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ p ≥ n₀, ∀ q ≥ n₀,
        ∀ t ∈ Set.univ \ A, ‖fn q t - fn p t‖ ≤ ε := by
  let g : T → W := fun t ↦ limUnder atTop (fun n ↦ fn n t)
  have hg_tendsto : ∀ᵐ t ∂μ, Tendsto (fun n ↦ fn n t) atTop (𝓝 (g t)) := by
    filter_upwards [hcauchy] with t ht
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete ht
    have hlim : g t = w := hw.limUnder_eq
    rwa [hlim]
  have hg_aesm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (fn n).aestronglyMeasurable) hg_tendsto
  let f : T →ₘ[μ] W := AEEqFun.mk g hg_aesm
  have hf_tendsto : ∀ᵐ t ∂μ, Tendsto (fun n ↦ fn n t) atTop (𝓝 (f t)) := by
    filter_upwards [hg_tendsto, AEEqFun.coeFn_mk g hg_aesm] with t ht hfg
    rwa [hfg]
  obtain ⟨A, hA_meas, hμA, hunif⟩ := egorov_ae_tendsto hμ fn f hf_tendsto hm
  refine ⟨A, hA_meas, hμA, fun ε hε ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨n₀, fun p hp q hq t ht ↦ ?_⟩
  calc
    ‖fn q t - fn p t‖ = ‖(fn q t - f t) - (fn p t - f t)‖ := by abel_nf
    _ ≤ ‖fn q t - f t‖ + ‖fn p t - f t‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hn₀ q hq t ht) (hn₀ p hp t ht)
    _ = ε := add_halves ε

/-! ### Finite Measurable $\mu$-Partitions and Common Refinements -/

/-- A finite measurable $\mu$-partition of `T` into pairwise disjoint measurable atoms of strictly
positive finite measure covering `Set.univ` up to a `μ`-null set. -/
structure MeasurablePartition {T : Type*} [MeasurableSpace T] (μ : Measure T) where
  /-- Finite set of partition atoms. -/
  parts : Finset (Set T)
  /-- Measurability of every atom. -/
  measurableSet_mem : ∀ A ∈ parts, MeasurableSet A
  /-- Strict positivity of the measure of every atom. -/
  measure_pos : ∀ A ∈ parts, 0 < μ A
  /-- Finiteness of the measure of every atom. -/
  measure_lt_top : ∀ A ∈ parts, μ A < ⊤
  /-- Pairwise disjointness of distinct atoms. -/
  pairwiseDisjoint : (parts : Set (Set T)).PairwiseDisjoint id
  /-- `μ`-almost everywhere covering of `Set.univ`. -/
  ae_cover : μ (Set.univ \ ⋃ A ∈ parts, A) = 0

namespace MeasurablePartition

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

@[ext]
theorem ext {K G : MeasurablePartition μ} (h : K.parts = G.parts) : K = G := by
  cases K; cases G; congr

theorem measure_ne_zero (K : MeasurablePartition μ) {A : Set T} (hA : A ∈ K.parts) :
    μ A ≠ 0 :=
  (K.measure_pos A hA).ne'

theorem measure_ne_top (K : MeasurablePartition μ) {A : Set T} (hA : A ∈ K.parts) :
    μ A ≠ ⊤ :=
  (K.measure_lt_top A hA).ne

theorem measureReal_pos (K : MeasurablePartition μ) {A : Set T} (hA : A ∈ K.parts) :
    0 < μ.real A :=
  ENNReal.toReal_pos (K.measure_ne_zero hA) (K.measure_ne_top hA)

theorem measureReal_ne_zero (K : MeasurablePartition μ) {A : Set T} (hA : A ∈ K.parts) :
    μ.real A ≠ 0 :=
  (K.measureReal_pos hA).ne'

/-- Almost every point of `T` belongs to some atom of `K`. -/
theorem ae_mem_parts (K : MeasurablePartition μ) :
    ∀ᵐ t ∂μ, ∃ A ∈ K.parts, t ∈ A := by
  have h0 : μ {t : T | ¬∃ A ∈ K.parts, t ∈ A} = 0 := by
    have hset : {t : T | ¬∃ A ∈ K.parts, t ∈ A} = Set.univ \ ⋃ A ∈ K.parts, A := by
      ext t
      simp
    rw [hset]
    exact K.ae_cover
  exact ae_iff.mpr h0

/-- Any point lying in two atoms of `K` forces the atoms to be equal. -/
theorem eq_of_mem_of_mem (K : MeasurablePartition μ) {A₁ A₂ : Set T}
    (hA₁ : A₁ ∈ K.parts) (hA₂ : A₂ ∈ K.parts) {t : T} (ht₁ : t ∈ A₁) (ht₂ : t ∈ A₂) :
    A₁ = A₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (K.pairwiseDisjoint hA₁ hA₂ hne) ht₁ ht₂

/-- Trivial measurable partition of a finite measure space (`{Set.univ}` when `0 < μ Set.univ`,
and `∅` when `μ Set.univ = 0`). -/
noncomputable def trivial (μ : Measure T) (hμ : μ Set.univ < ⊤) : MeasurablePartition μ where
  parts := @ite _ (0 < μ Set.univ) (Classical.propDecidable _) {Set.univ} ∅
  measurableSet_mem A hA := by
    split_ifs at hA with hpos
    · simp only [Finset.mem_singleton] at hA
      exact hA ▸ MeasurableSet.univ
    · simp at hA
  measure_pos A hA := by
    split_ifs at hA with hpos
    · simp only [Finset.mem_singleton] at hA
      exact hA ▸ hpos
    · simp at hA
  measure_lt_top A hA := by
    split_ifs at hA with hpos
    · simp only [Finset.mem_singleton] at hA
      exact hA ▸ hμ
    · simp at hA
  pairwiseDisjoint A₁ h₁ A₂ h₂ hne := by
    split_ifs at h₁ h₂ with hpos
    · simp only [Finset.coe_singleton, Set.mem_singleton_iff] at h₁ h₂
      exact (hne (h₁.trans h₂.symm)).elim
    · simp at h₁
  ae_cover := by
    split_ifs with hpos
    · simp
    · simp only [not_lt, nonpos_iff_eq_zero] at hpos
      simpa using hpos

end MeasurablePartition

/-- Refinement relation `K ≤ G` on measurable partitions: every atom of `G` is contained up to
`μ`-measure zero in an atom of `K`. -/
instance instLEMeasurablePartition {T : Type*} [MeasurableSpace T] {μ : Measure T} :
    LE (MeasurablePartition μ) where
  le K G := ∀ B ∈ G.parts, ∃ A ∈ K.parts, μ (B \ A) = 0

namespace MeasurablePartition

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

theorem le_def (K G : MeasurablePartition μ) :
    (K ≤ G) ↔ ∀ B ∈ G.parts, ∃ A ∈ K.parts, μ (B \ A) = 0 :=
  Iff.rfl

instance instPreorder : Preorder (MeasurablePartition μ) where
  le_refl K B hB := ⟨B, hB, by simp⟩
  le_trans K₁ K₂ K₃ h₁₂ h₂₃ C hC := by
    obtain ⟨B, hB, hCB⟩ := h₂₃ C hC
    obtain ⟨A, hA, hBA⟩ := h₁₂ B hB
    refine ⟨A, hA, measure_mono_null (fun t ht ↦ ?_) (measure_union_null hCB hBA)⟩
    by_cases htB : t ∈ B
    · exact Or.inr ⟨htB, ht.2⟩
    · exact Or.inl ⟨ht.1, htB⟩

/-- Under `K ≤ G`, the atom `A ∈ K.parts` containing `B ∈ G.parts` up to measure zero is unique. -/
theorem existsUnique_mem_of_le {K G : MeasurablePartition μ} (hKG : K ≤ G)
    {B : Set T} (hB : B ∈ G.parts) :
    ∃! A, A ∈ K.parts ∧ μ (B \ A) = 0 := by
  obtain ⟨A, hA, hBA⟩ := hKG B hB
  refine ⟨A, ⟨hA, hBA⟩, fun A' ⟨hA', hBA'⟩ ↦ ?_⟩
  by_contra hne
  have hdisj : Disjoint A' A := K.pairwiseDisjoint hA' hA hne
  have hsub : B ⊆ (B \ A') ∪ (B \ A) := fun t ht ↦ by
    by_cases htA' : t ∈ A'
    · exact Or.inr ⟨ht, Set.disjoint_left.mp hdisj htA'⟩
    · exact Or.inl ⟨ht, htA'⟩
  have h0 : μ B = 0 := measure_mono_null hsub (measure_union_null hBA' hBA)
  exact (G.measure_ne_zero hB) h0

/-- Refinement `K ≤ G` is equivalent to expressing every atom `A ∈ K.parts` up to `μ`-measure zero
as the union of the atoms `B ∈ G.parts` essentially contained in `A`. -/
theorem le_iff_ae_biUnion (K G : MeasurablePartition μ) :
    K ≤ G ↔ ∀ A ∈ K.parts,
      (A : Set T) =ᵐ[μ] ⋃ (B ∈ G.parts) (_ : μ (B \ A) = 0), B := by
  constructor
  · intro hKG A hA
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hsub : A \ (⋃ (B ∈ G.parts) (_ : μ (B \ A) = 0), B) ⊆
          (Set.univ \ ⋃ B ∈ G.parts, B) ∪
            ⋃ B ∈ G.parts, (A ∩ B) \ (⋃ (B' ∈ G.parts) (_ : μ (B' \ A) = 0), B') := by
        intro t ⟨htA, htn⟩
        by_cases htU : t ∈ ⋃ B ∈ G.parts, B
        · obtain ⟨B, hB, htB⟩ := Set.mem_iUnion₂.mp htU
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨B, hB, ⟨htA, htB⟩, htn⟩)
        · exact Or.inl ⟨Set.mem_univ t, htU⟩
      refine measure_mono_null hsub (measure_union_null G.ae_cover ?_)
      have hbi : μ (⋃ B ∈ (G.parts : Set (Set T)),
          (A ∩ B) \ (⋃ (B' ∈ G.parts) (_ : μ (B' \ A) = 0), B')) = 0 := by
        rw [measure_biUnion_null_iff G.parts.countable_toSet]
        intro B hB
        obtain ⟨A', hA', hBA'⟩ := hKG B hB
        by_cases hAA' : A' = A
        · subst hAA'
          have hemp : (A' ∩ B) \ (⋃ (B' ∈ G.parts) (_ : μ (B' \ A') = 0), B') = ∅ := by
            ext t
            simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_empty_iff_false,
              iff_false, not_and, not_not]
            intro ⟨_, htB⟩
            exact ⟨B, hB, hBA', htB⟩
          simp [hemp]
        · have hsubB : (A ∩ B) \ (⋃ (B' ∈ G.parts) (_ : μ (B' \ A) = 0), B') ⊆ B \ A' := by
            rintro t ⟨⟨htA, htB⟩, _⟩
            exact ⟨htB, Set.disjoint_left.mp (K.pairwiseDisjoint hA hA' (Ne.symm hAA')) htA⟩
          exact measure_mono_null hsubB hBA'
      simpa only [Finset.mem_coe] using hbi
    · have hdiff : (⋃ (B ∈ G.parts) (_ : μ (B \ A) = 0), B) \ A =
          ⋃ (B ∈ (G.parts : Set (Set T))), (⋃ (_ : μ (B \ A) = 0), (B \ A)) := by
        ext t
        simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_coe, exists_prop]
        exact ⟨fun ⟨⟨B, hB, hBA, htB⟩, htA⟩ ↦ ⟨B, hB, hBA, htB, htA⟩,
          fun ⟨B, hB, hBA, htB, htA⟩ ↦ ⟨⟨B, hB, hBA, htB⟩, htA⟩⟩
      rw [hdiff, measure_biUnion_null_iff G.parts.countable_toSet]
      intro B _
      by_cases hBA : μ (B \ A) = 0 <;> simp [hBA]
  · intro hU B hB
    have hB_pos : 0 < μ B := G.measure_pos B hB
    have hB_le : μ B ≤ μ (B \ ⋃ A ∈ K.parts, A) + ∑ A ∈ K.parts, μ (B ∩ A) := by
      calc
        μ B ≤ μ ((B \ ⋃ A ∈ K.parts, A) ∪ ⋃ A ∈ K.parts, B ∩ A) := by
          refine measure_mono fun t ht ↦ ?_
          by_cases htU : t ∈ ⋃ A ∈ K.parts, A
          · obtain ⟨A, hA, htA⟩ := Set.mem_iUnion₂.mp htU
            exact Or.inr (Set.mem_iUnion₂.mpr ⟨A, hA, ht, htA⟩)
          · exact Or.inl ⟨ht, htU⟩
        _ ≤ μ (B \ ⋃ A ∈ K.parts, A) + μ (⋃ A ∈ K.parts, B ∩ A) := measure_union_le _ _
        _ ≤ μ (B \ ⋃ A ∈ K.parts, A) + ∑ A ∈ K.parts, μ (B ∩ A) := by
          gcongr
          exact measure_biUnion_finset_le K.parts (fun A ↦ B ∩ A)
    have hcov0 : μ (B \ ⋃ A ∈ K.parts, A) = 0 :=
      measure_mono_null (Set.sdiff_subset_sdiff (Set.subset_univ B) Subset.rfl) K.ae_cover
    rw [hcov0, zero_add] at hB_le
    have hexA : ∃ A ∈ K.parts, 0 < μ (B ∩ A) := by
      by_contra! hall
      have hsum0 : ∑ A ∈ K.parts, μ (B ∩ A) = 0 :=
        Finset.sum_eq_zero fun A hA ↦ nonpos_iff_eq_zero.mp (hall A hA)
      exact hB_pos.ne' (nonpos_iff_eq_zero.mp (hB_le.trans_eq hsum0))
    obtain ⟨A, hA, hBA_pos⟩ := hexA
    have hcongr : μ (B ∩ A) =
        μ (B ∩ ⋃ (B' ∈ G.parts) (_ : μ (B' \ A) = 0), B') :=
      measure_congr (EventuallyEqSet.inter (.rfl) (hU A hA))
    rw [hcongr, Set.inter_iUnion₂] at hBA_pos
    have hexB' : ∃ B' ∈ G.parts, 0 < μ (B ∩ ⋃ (_ : μ (B' \ A) = 0), B') := by
      by_contra! hall
      have h0 : μ (⋃ B' ∈ (G.parts : Set (Set T)), B ∩ ⋃ (_ : μ (B' \ A) = 0), B') = 0 :=
        (measure_biUnion_null_iff G.parts.countable_toSet).mpr fun B' hB' ↦
          nonpos_iff_eq_zero.mp (hall B' hB')
      simp only [Finset.mem_coe] at h0
      exact hBA_pos.ne' h0
    obtain ⟨B', hB', hBB'_pos⟩ := hexB'
    by_cases hB'A : μ (B' \ A) = 0
    · simp only [hB'A, Set.iUnion_true] at hBB'_pos
      obtain ⟨t, htB, htB'⟩ := nonempty_of_measure_ne_zero hBB'_pos.ne'
      have hBB' : B = B' := G.eq_of_mem_of_mem hB hB' htB htB'
      exact ⟨A, hA, hBB' ▸ hB'A⟩
    · simp [hB'A] at hBB'_pos

/-- Common refinement of two measurable partitions `K` and `G`, consisting of all positive-measure
pairwise intersections `A ∩ B` for `A ∈ K.parts` and `B ∈ G.parts`. -/
noncomputable def commonRefinement (K G : MeasurablePartition μ) : MeasurablePartition μ where
  parts :=
    (@Finset.image (Set T × Set T) (Set T) (Classical.decEq _)
      (fun p ↦ p.1 ∩ p.2) (K.parts ×ˢ G.parts)).filter (fun C ↦ 0 < μ C)
  measurableSet_mem C hC := by
    classical
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product] at hC
    obtain ⟨⟨⟨A, B⟩, ⟨hA, hB⟩, rfl⟩, _⟩ := hC
    exact (K.measurableSet_mem A hA).inter (G.measurableSet_mem B hB)
  measure_pos C hC := by
    classical
    rw [Finset.mem_filter] at hC
    exact hC.2
  measure_lt_top C hC := by
    classical
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product] at hC
    obtain ⟨⟨⟨A, B⟩, ⟨hA, _⟩, rfl⟩, _⟩ := hC
    exact (measure_mono Set.inter_subset_left).trans_lt (K.measure_lt_top A hA)
  pairwiseDisjoint C₁ h₁ C₂ h₂ hne := by
    classical
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_product] at h₁ h₂
    obtain ⟨⟨⟨A₁, B₁⟩, ⟨hA₁, hB₁⟩, rfl⟩, _⟩ := h₁
    obtain ⟨⟨⟨A₂, B₂⟩, ⟨hA₂, hB₂⟩, rfl⟩, _⟩ := h₂
    by_cases hA : A₁ = A₂
    · subst hA
      have hB : B₁ ≠ B₂ := fun hB ↦ hne (congrArg (A₁ ∩ ·) hB)
      exact (G.pairwiseDisjoint hB₁ hB₂ hB).mono Set.inter_subset_right Set.inter_subset_right
    · exact (K.pairwiseDisjoint hA₁ hA₂ hA).mono Set.inter_subset_left Set.inter_subset_left
  ae_cover := by
    classical
    let P := (@Finset.image (Set T × Set T) (Set T) (Classical.decEq _)
      (fun p ↦ p.1 ∩ p.2) (K.parts ×ˢ G.parts)).filter (fun C ↦ 0 < μ C)
    have hsub : Set.univ \ (⋃ C ∈ P, C) ⊆
        (Set.univ \ ⋃ A ∈ K.parts, A) ∪ (Set.univ \ ⋃ B ∈ G.parts, B) ∪
          ⋃ p ∈ K.parts ×ˢ G.parts, if 0 < μ (p.1 ∩ p.2) then ∅ else p.1 ∩ p.2 := by
      intro t ⟨_, htn⟩
      by_cases htK : t ∈ ⋃ A ∈ K.parts, A
      · by_cases htG : t ∈ ⋃ B ∈ G.parts, B
        · obtain ⟨A, hA, htA⟩ := Set.mem_iUnion₂.mp htK
          obtain ⟨B, hB, htB⟩ := Set.mem_iUnion₂.mp htG
          right
          refine Set.mem_iUnion₂.mpr ⟨(A, B), Finset.mem_product.mpr ⟨hA, hB⟩, ?_⟩
          split_ifs with hpos
          · exfalso
            refine htn (Set.mem_iUnion₂.mpr ⟨A ∩ B, ?_, htA, htB⟩)
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr ⟨hA, hB⟩, rfl⟩, hpos⟩
          · exact ⟨htA, htB⟩
        · exact Or.inl (Or.inr ⟨Set.mem_univ t, htG⟩)
      · exact Or.inl (Or.inl ⟨Set.mem_univ t, htK⟩)
    refine measure_mono_null hsub (measure_union_null (measure_union_null K.ae_cover G.ae_cover) ?_)
    have hbi : μ (⋃ p ∈ ((K.parts ×ˢ G.parts : Finset (Set T × Set T)) : Set (Set T × Set T)),
        if 0 < μ (p.1 ∩ p.2) then ∅ else p.1 ∩ p.2) = 0 := by
      rw [measure_biUnion_null_iff (K.parts ×ˢ G.parts).countable_toSet]
      intro p _
      split_ifs with hpos
      · simp
      · exact nonpos_iff_eq_zero.mp (not_lt.mp hpos)
    simpa only [Finset.mem_coe] using hbi

theorem mem_commonRefinement_parts (K G : MeasurablePartition μ) {C : Set T} :
    C ∈ (commonRefinement K G).parts ↔
      (∃ A ∈ K.parts, ∃ B ∈ G.parts, A ∩ B = C) ∧ 0 < μ C := by
  classical
  change C ∈ (@Finset.image (Set T × Set T) (Set T) (Classical.decEq _)
    (fun p ↦ p.1 ∩ p.2) (K.parts ×ˢ G.parts)).filter (fun C ↦ 0 < μ C) ↔ _
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨A, B⟩, hmem, rfl⟩, hpos⟩
    rw [Finset.mem_product] at hmem
    exact ⟨⟨A, hmem.1, B, hmem.2, rfl⟩, hpos⟩
  · rintro ⟨⟨A, hA, B, hB, rfl⟩, hpos⟩
    exact ⟨⟨(A, B), Finset.mem_product.mpr ⟨hA, hB⟩, rfl⟩, hpos⟩

theorem le_commonRefinement_left (K G : MeasurablePartition μ) :
    K ≤ commonRefinement K G := by
  intro C hC
  rw [mem_commonRefinement_parts] at hC
  obtain ⟨⟨A, hA, B, _, rfl⟩, _⟩ := hC
  refine ⟨A, hA, ?_⟩
  have hsub : (A ∩ B) \ A ⊆ ∅ := fun t ⟨⟨htA, _⟩, htn⟩ ↦ (htn htA).elim
  exact measure_mono_null hsub measure_empty

theorem le_commonRefinement_right (K G : MeasurablePartition μ) :
    G ≤ commonRefinement K G := by
  intro C hC
  rw [mem_commonRefinement_parts] at hC
  obtain ⟨⟨A, _, B, hB, rfl⟩, _⟩ := hC
  refine ⟨B, hB, ?_⟩
  have hsub : (A ∩ B) \ B ⊆ ∅ := fun t ⟨⟨_, htB⟩, htn⟩ ↦ (htn htB).elim
  exact measure_mono_null hsub measure_empty

end MeasurablePartition

/-- Given any sequence of measurable partitions `Kn`, there exists a monotone sequence of
measurable partitions `Sn` such that `Kn n ≤ Sn j` whenever `n ≤ j`. -/
theorem exists_monotone_commonRefinement_seq {T : Type*} [MeasurableSpace T] {μ : Measure T}
    (Kn : ℕ → MeasurablePartition μ) :
    ∃ Sn : ℕ → MeasurablePartition μ,
      (∀ i j, i ≤ j → Sn i ≤ Sn j) ∧ ∀ n j, n ≤ j → Kn n ≤ Sn j := by
  let Sn : ℕ → MeasurablePartition μ :=
    Nat.rec (Kn 0) fun n S ↦ S.commonRefinement (Kn (n + 1))
  have hmono : Monotone Sn :=
    monotone_nat_of_le_succ fun n ↦ MeasurablePartition.le_commonRefinement_left _ _
  have hKn : ∀ n, Kn n ≤ Sn n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact MeasurablePartition.le_commonRefinement_right _ _
  exact ⟨Sn, fun i j hij ↦ hmono hij, fun n j hnj ↦ (hKn n).trans (hmono hnj)⟩

end Papers.arxiv_2112_00349
