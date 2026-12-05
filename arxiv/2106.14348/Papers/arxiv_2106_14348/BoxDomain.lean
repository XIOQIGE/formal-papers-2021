module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianguo Huang, Haoqin Wang, Tao Zhou, "An
   augmented Lagrangian deep learning method for variational problems with essential boundary
   conditions", arXiv:2106.14348, https://arxiv.org/abs/2106.14348, DOI:
   https://doi.org/10.4208/cicp.OA-2021-0176. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.Spectral.DirichletMaxMin.Geometry
public import PaperLib.Analysis.Spectral.WeightedRobinSteklov.Trace

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Box Domains, Classical `C¹` Sobolev Lifting, Trace Density, and Uniform Evaluation Grids

Domain geometry, Sobolev boundary-trace lifting, and uniform test-grid error metrics in Lean with
standard axioms for Jianguo Huang, Haoqin Wang, and Tao Zhou, *An Augmented Lagrangian Deep
Learning Method for Variational Problems with Essential Boundary Conditions* (`arXiv:2106.14348`):

1. **Open boxes and general-dimension Lipschitz regularity**: defines `unitCube` as
   `TauCeti.PDE.boxDomain 0 1`, proves closure, frontier, convexity, preconnectedness, boundedness,
   and exact Lebesgue volume formulas on `boxDomain a b` and `unitCube d`, and proves for `0 < d`
   that every nondegenerate open box `∏ᵢ (aᵢ, bᵢ)` (and `(0, 1)^d`) satisfies
   `MeasureTheory.IsBoundedLipschitzDomain` via Householder-reflected diagonal graph charts.
2. **Classical `C¹` lifting into `W^{1,2}(Ω)` and `L²(∂Ω)` trace density**: constructs
   `w1pOfContDiff` lifting any `C¹` function on `ℝ^d` to `TauCeti.W1p volume Ω 2` on bounded open
   `Ω`, identifies its a.e. value, weak gradient, and boundary trace `frontierTraceEuclidL`,
   characterizes `w1p0Submodule` membership when vanishing on `∂Ω`, and proves `DenseRange` of
   `frontierTraceEuclidL` on every bounded Lipschitz domain.
3. **Uniform grid `Ω_h` and discrete maximum error metrics**: formalizes `Ω_h = {i / N}^d`, its
   partition into `Ω ∩ Ω_h` and `Γ ∩ Ω_h`, vertex counts `(N + 1)^d` and `(N - 1)^d`, nonemptiness
   (including `N = 64`, `h = 2⁻⁶`), `discreteMaxNorm`, and `absErrorIn`, `relErrorIn`,
   `absErrorBd`, `relErrorBd`.

## Main declarations

* **Open boxes**: `Papers.arxiv_2106_14348.unitCube`,
  `Papers.arxiv_2106_14348.mem_unitCube_iff`, `Papers.arxiv_2106_14348.closure_boxDomain_eq`,
  `Papers.arxiv_2106_14348.closure_unitCube_eq`,
  `Papers.arxiv_2106_14348.mem_frontier_boxDomain_iff`,
  `Papers.arxiv_2106_14348.mem_frontier_unitCube_iff`,
  `Papers.arxiv_2106_14348.convex_boxDomain`,
  `Papers.arxiv_2106_14348.isPreconnected_boxDomain`,
  `Papers.arxiv_2106_14348.isBounded_boxDomain`, `Papers.arxiv_2106_14348.nonempty_unitCube`,
  `Papers.arxiv_2106_14348.volume_boxDomain`, `Papers.arxiv_2106_14348.volume_unitCube`,
  `Papers.arxiv_2106_14348.volume_real_unitCube`,
  `Papers.arxiv_2106_14348.isBoundedLipschitzDomain_boxDomain`,
  `Papers.arxiv_2106_14348.isBoundedLipschitzDomain_unitCube`.
* **`C¹` Sobolev lifting & trace density**: `Papers.arxiv_2106_14348.w1pOfContDiff`,
  `Papers.arxiv_2106_14348.value_w1pOfContDiff_ae`,
  `Papers.arxiv_2106_14348.gradient_w1pOfContDiff_ae`,
  `Papers.arxiv_2106_14348.w1pOfContDiff_zero`, `Papers.arxiv_2106_14348.w1pOfContDiff_add`,
  `Papers.arxiv_2106_14348.w1pOfContDiff_smul`, `Papers.arxiv_2106_14348.w1pOfContDiff_sub`,
  `Papers.arxiv_2106_14348.frontierTrace_w1pOfContDiff_ae`,
  `Papers.arxiv_2106_14348.w1pOfContDiff_mem_w1p0Submodule_of_eq_zero`,
  `Papers.arxiv_2106_14348.denseRange_frontierTraceEuclidL`.
* **Uniform grid & error metrics**: `Papers.arxiv_2106_14348.gridPoint`,
  `Papers.arxiv_2106_14348.injective_gridPoint`, `Papers.arxiv_2106_14348.gridVertices`,
  `Papers.arxiv_2106_14348.card_gridVertices`,
  `Papers.arxiv_2106_14348.interiorGridVertices`,
  `Papers.arxiv_2106_14348.mem_interiorGridVertices_iff`,
  `Papers.arxiv_2106_14348.card_interiorGridVertices`,
  `Papers.arxiv_2106_14348.nonempty_interiorGridVertices`,
  `Papers.arxiv_2106_14348.nonempty_interiorGridVertices_sixtyFour`,
  `Papers.arxiv_2106_14348.boundaryGridVertices`,
  `Papers.arxiv_2106_14348.mem_boundaryGridVertices_iff`,
  `Papers.arxiv_2106_14348.nonempty_boundaryGridVertices`,
  `Papers.arxiv_2106_14348.disjoint_interiorGridVertices_boundaryGridVertices`,
  `Papers.arxiv_2106_14348.interiorGridVertices_union_boundaryGridVertices`,
  `Papers.arxiv_2106_14348.discreteMaxNorm`,
  `Papers.arxiv_2106_14348.discreteMaxNorm_add_le`,
  `Papers.arxiv_2106_14348.discreteMaxNorm_eq_zero_iff`, `Papers.arxiv_2106_14348.absErrorIn`,
  `Papers.arxiv_2106_14348.relErrorIn`, `Papers.arxiv_2106_14348.absErrorBd`,
  `Papers.arxiv_2106_14348.relErrorBd`, `Papers.arxiv_2106_14348.absErrorIn_eq_zero_iff`,
  `Papers.arxiv_2106_14348.relErrorIn_eq_zero_iff`,
  `Papers.arxiv_2106_14348.absErrorBd_eq_zero_iff`,
  `Papers.arxiv_2106_14348.relErrorBd_eq_zero_iff`,
  `Papers.arxiv_2106_14348.discreteMaxNorm_gridVertices_sub_eq_max`.

## Source correspondence

Corresponds to `revision.tex`:
* Section 2 (domain setup, line 115, and computational box `Ω = (0, 1)^d`, line 511): `unitCube`,
  `closure_boxDomain_eq`, `closure_unitCube_eq`, `mem_frontier_boxDomain_iff`,
  `mem_frontier_unitCube_iff`, `isBoundedLipschitzDomain_boxDomain`,
  `isBoundedLipschitzDomain_unitCube`, `w1pOfContDiff`, `frontierTrace_w1pOfContDiff_ae`,
  `w1pOfContDiff_mem_w1p0Submodule_of_eq_zero`, `denseRange_frontierTraceEuclidL`.
* Section 4 (uniform grid `Ω_h` and discrete error metrics, lines 511–530): `gridPoint`,
  `gridVertices`, `interiorGridVertices`, `boundaryGridVertices`, `discreteMaxNorm`, `absErrorIn`,
  `relErrorIn`, `absErrorBd`, `relErrorBd`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_14348

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Open Boxes `boxDomain a b`, the Unit Cube `(0, 1)^d`, and Lipschitz Regularity -/

section BoxGeometry

/-- The open `d`-dimensional unit hypercube `Ω = (0, 1)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) := TauCeti.PDE.boxDomain 0 1
/-- Definitional unfolding of `unitCube` as `TauCeti.PDE.boxDomain 0 1`. -/
theorem unitCube_def (d : ℕ) : unitCube d = TauCeti.PDE.boxDomain 0 1 := by rfl
@[simp, grind =] theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i, x i ∈ Set.Ioo 0 1 := by simp [unitCube_def]

/-- Every axis-aligned open box `∏ᵢ (aᵢ, bᵢ)` in `ℝ^d` is convex. -/
theorem convex_boxDomain {d : ℕ} (a b : Fin d → ℝ) :
    Convex ℝ (TauCeti.PDE.boxDomain a b : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx y hy u v hu hv huv
  rw [SetLike.mem_coe, TauCeti.PDE.mem_boxDomain] at hx hy ⊢
  exact fun i ↦ by
    simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      (convex_Ioo (a i) (b i)) (hx i) (hy i) hu hv huv

/-- Every axis-aligned open box `∏ᵢ (aᵢ, bᵢ)` in `ℝ^d` is preconnected. -/
theorem isPreconnected_boxDomain {d : ℕ} (a b : Fin d → ℝ) :
    IsPreconnected (TauCeti.PDE.boxDomain a b : Set (EuclideanSpace ℝ (Fin d))) :=
  (convex_boxDomain a b).isPreconnected

/-- Every axis-aligned open box `∏ᵢ (aᵢ, bᵢ)` in `ℝ^d` is metrically bounded. -/
theorem isBounded_boxDomain {d : ℕ} (a b : Fin d → ℝ) :
    Bornology.IsBounded (TauCeti.PDE.boxDomain a b : Set (EuclideanSpace ℝ (Fin d))) :=
  (Metric.isBounded_iff_subset_closedBall 0).2
    ⟨Real.sqrt (∑ i : Fin d, (max |a i| |b i|) ^ 2), fun x hx ↦ by
      rw [SetLike.mem_coe, TauCeti.PDE.mem_boxDomain] at hx
      rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg x)]
      refine Real.sqrt_le_sqrt ?_; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_le_sum fun i _ ↦ by
        simpa only [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg (x i)) (abs_le.2
          ⟨by linarith [(hx i).1, neg_le_abs (a i), le_max_left |a i| |b i|],
           by linarith [(hx i).2, le_abs_self (b i), le_max_right |a i| |b i|]⟩) 2⟩

/-- The open unit cube `(0, 1)^d` is nonempty in every dimension `d`. -/
theorem nonempty_unitCube (d : ℕ) :
    (unitCube d : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
  rw [unitCube_def, TauCeti.PDE.nonempty_boxDomain_iff]; exact fun _ ↦ zero_lt_one

/-- When `a i < b i` for every coordinate `i`, the closure of the open box `∏ᵢ (aᵢ, bᵢ)` is the
closed box `∏ᵢ [aᵢ, bᵢ]`. -/
theorem closure_boxDomain_eq {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    closure (TauCeti.PDE.boxDomain a b : Set (EuclideanSpace ℝ (Fin d))) =
      {x | ∀ i, x i ∈ Set.Icc (a i) (b i)} := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal (fun x hx i ↦ Ioo_subset_Icc_self (TauCeti.PDE.mem_boxDomain.mp hx i)) ?_
    have hclosed : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a i) (b i)} =
        ⋂ i : Fin d, (EuclideanSpace.proj i) ⁻¹' Set.Icc (a i) (b i) := by ext x; simp
    rw [hclosed]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
  · intro x hx; rw [Metric.mem_closure_iff]; intro ε hε
    let mid : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (a i + b i) / 2
    let denom : ℝ := 2 * (‖mid - x‖ + 1)
    have hdenom_pos : 0 < denom := by have := norm_nonneg (mid - x); positivity
    let t : ℝ := min (1 / 2) (ε / denom)
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε hdenom_pos)
    have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨x + t • (mid - x), ?_, ?_⟩
    · rw [SetLike.mem_coe, TauCeti.PDE.mem_boxDomain]; intro i
      have hmidi : mid i = (a i + b i) / 2 := rfl
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hmidi, Set.mem_Ioo]
      constructor <;> nlinarith [hab i, (hx i).1, (hx i).2]
    · rw [dist_eq_norm, show x - (x + t • (mid - x)) = -(t • (mid - x)) by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans_lt <|
        (mul_lt_mul_of_pos_left (by dsimp only [denom]; linarith [norm_nonneg (mid - x)])
          (div_pos hε hdenom_pos)).trans_eq (div_mul_cancel₀ ε hdenom_pos.ne')

/-- The closure of the open unit cube `(0, 1)^d` is the closed unit cube `[0, 1]^d`. -/
theorem closure_unitCube_eq (d : ℕ) :
    closure (unitCube d : Set (EuclideanSpace ℝ (Fin d))) =
      {x | ∀ i, x i ∈ Set.Icc 0 1} := by
  rw [unitCube_def, closure_boxDomain_eq (a := 0) (b := 1) fun _ ↦ zero_lt_one]; rfl

/-- When `a i < b i` for every coordinate `i`, `x ∈ frontier (boxDomain a b)` if and only if
`a i ≤ x i ≤ b i` for all `i` and `x i ∈ {a i, b i}` for some `i`. -/
theorem mem_frontier_boxDomain_iff {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ frontier (TauCeti.PDE.boxDomain a b : Set (EuclideanSpace ℝ (Fin d))) ↔
      (∀ i, x i ∈ Set.Icc (a i) (b i)) ∧ ∃ i, x i = a i ∨ x i = b i := by
  change x ∈ closure (TauCeti.PDE.boxDomain a b : Set _) ∧
      x ∉ interior (TauCeti.PDE.boxDomain a b : Set _) ↔ _
  rw [closure_boxDomain_eq hab, (TauCeti.PDE.boxDomain a b).isOpen.interior_eq,
    SetLike.mem_coe, TauCeti.PDE.mem_boxDomain, mem_ofPred_eq]
  refine ⟨fun ⟨hcl, hnin⟩ ↦ ⟨hcl, ?_⟩, fun ⟨hcl, ⟨i, hi⟩⟩ ↦ ⟨hcl, fun hin ↦ ?_⟩⟩
  · simp only [Set.mem_Ioo] at hnin; push Not at hnin; obtain ⟨i, hi⟩ := hnin
    exact ⟨i, (hcl i).1.eq_or_lt.imp Eq.symm fun hlo ↦ le_antisymm (hcl i).2 (hi hlo)⟩
  · exact hi.elim (hin i).1.ne' (hin i).2.ne

/-- Membership characterization for the boundary `Γ = ∂((0, 1)^d)` of the open unit cube. -/
theorem mem_frontier_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ frontier (unitCube d : Set (EuclideanSpace ℝ (Fin d))) ↔
      (∀ i, x i ∈ Set.Icc 0 1) ∧ ∃ i, x i = 0 ∨ x i = 1 := by
  rw [unitCube_def, mem_frontier_boxDomain_iff (a := 0) (b := 1) fun _ ↦ zero_lt_one]; rfl

/-- Exact Lebesgue volume of the open box `∏ᵢ (aᵢ, bᵢ)` in `ℝ^d`:
`volume (boxDomain a b) = ∏ᵢ ENNReal.ofReal (bᵢ - aᵢ)`. -/
theorem volume_boxDomain {d : ℕ} (a b : Fin d → ℝ) :
    volume (TauCeti.PDE.boxDomain a b : Set (EuclideanSpace ℝ (Fin d))) =
      ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  rw [← hmp.measure_preimage (TauCeti.PDE.boxDomain a b).isOpen.measurableSet.nullMeasurableSet]
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
      (TauCeti.PDE.boxDomain a b : Set (EuclideanSpace ℝ (Fin d))) =
      Set.univ.pi fun i : Fin d ↦ Set.Ioo (a i) (b i) := by ext y; simp
  rw [hpre, volume_pi, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ Real.volume_Ioo

/-- The `d`-dimensional Lebesgue measure of `(0, 1)^d` equals `1` in `ℝ≥0∞`. -/
@[simp, grind =] theorem volume_unitCube (d : ℕ) :
    volume (unitCube d : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
  rw [unitCube_def, volume_boxDomain]; simp

/-- The real-valued `d`-dimensional Lebesgue measure of `(0, 1)^d` equals `1`. -/
@[simp, grind =] theorem volume_real_unitCube (d : ℕ) :
    volume.real (unitCube d : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
  rw [Measure.real_def, volume_unitCube, ENNReal.toReal_one]

/-! #### General-Dimension Lipschitz Boundary Charts on Boxes -/

private lemma boxCoord_shift_iff {a_i b_i z_i Δ : ℝ} (hΔ : Δ < (b_i - a_i) / 2) :
    let s : ℝ := if z_i ≤ (a_i + b_i) / 2 then 1 else -1
    let dFace : ℝ := if z_i ≤ (a_i + b_i) / 2 then z_i - a_i else b_i - z_i
    ((a_i < z_i + s * Δ ∧ z_i + s * Δ < b_i) ↔ 0 < dFace + Δ) ∧
    ((a_i ≤ z_i + s * Δ ∧ z_i + s * Δ ≤ b_i) ↔ 0 ≤ dFace + Δ) ∧
    ((z_i + s * Δ = a_i ∨ z_i + s * Δ = b_i) ↔ dFace + Δ = 0) := by
  dsimp only; split_ifs with hmid
  · exact ⟨⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩,
      ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩,
      ⟨fun h ↦ h.elim (fun h' ↦ by linarith) (fun h' ↦ by linarith),
        fun h ↦ Or.inl (by linarith)⟩⟩
  · exact ⟨⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩,
      ⟨fun h ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩,
      ⟨fun h ↦ h.elim (fun h' ↦ by linarith) (fun h' ↦ by linarith),
        fun h ↦ Or.inr (by linarith)⟩⟩

private lemma euclideanSplitJoin_eq_add_smul_single {d : ℕ} (hd : 0 < d)
    (y' : EuclideanSpace ℝ (Fin (d - 1))) (t : ℝ) :
    @euclideanSplitJoin d y' t =
      @euclideanSplitJoin d y' 0 +
        t • EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ) := by
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclideanSplitJoin_apply,
    EuclideanSpace.single, PiLp.single_apply]
  by_cases hj : j.1 < d - 1
  · have hjne : j ≠ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    simp [hj, hjne]
  · have hjeq : j = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by
      ext; dsimp only; have := j.isLt; omega
    simp [hjeq]

private lemma euclideanSplitJoin_zero_sub {d : ℕ}
    (a' b' : EuclideanSpace ℝ (Fin (d - 1))) :
    @euclideanSplitJoin d a' 0 - @euclideanSplitJoin d b' 0 =
      @euclideanSplitJoin d (a' - b') 0 := by
  ext j; simp only [PiLp.sub_apply, euclideanSplitJoin_apply]; split_ifs <;> simp

private lemma boxProfile_zero_and_lipschitz {d : ℕ} (hd : 0 < d)
    (hne_univ : (Finset.univ : Finset (Fin d)).Nonempty) {M : ℝ} (hM_pos : 0 < M)
    {s dFace : Fin d → ℝ} (hs_abs : ∀ i, |s i| = 1) (hdFace_nonneg : ∀ i, 0 ≤ dFace i)
    {i₀ : Fin d} (hdFace_i₀ : dFace i₀ = 0)
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    let w₀ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) :=
      fun y' ↦ Q.symm (@euclideanSplitJoin d y' 0)
    let ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ :=
      fun y' ↦ Finset.univ.sup' hne_univ fun i ↦ -M * (dFace i + s i * w₀ y' i)
    ψ 0 = 0 ∧ ∀ a' b', |ψ a' - ψ b'| ≤ M * ‖a' - b'‖ := by
  intro w₀ ψ
  have hw₀_zero : w₀ 0 = 0 := by
    have h0 : @euclideanSplitJoin d 0 0 = 0 := by ext j; simp
    simp [w₀, h0]
  refine ⟨?_, fun a' b' ↦ ?_⟩
  · dsimp only [ψ]; rw [hw₀_zero]
    refine le_antisymm (Finset.sup'_le hne_univ _ fun i _ ↦ ?_) ?_
    · simp only [PiLp.zero_apply, mul_zero, add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hM_pos.le) (hdFace_nonneg i)
    · have hval0 : -M * (dFace i₀ + s i₀ * (0 : EuclideanSpace ℝ (Fin d)) i₀) = 0 := by
        simp [hdFace_i₀]
      exact hval0 ▸ Finset.le_sup'
        (fun i ↦ -M * (dFace i + s i * (0 : EuclideanSpace ℝ (Fin d)) i)) (Finset.mem_univ i₀)
  · dsimp only [ψ]
    have hdiff_norm : ‖w₀ a' - w₀ b'‖ = ‖a' - b'‖ := by
      dsimp only [w₀]
      rw [← map_sub, Q.symm.norm_map, euclideanSplitJoin_zero_sub,
        ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_euclideanSplitJoin hd]; ring
    have hcoord_lip : ∀ i : Fin d,
        |(-M * (dFace i + s i * w₀ a' i)) - (-M * (dFace i + s i * w₀ b' i))| ≤
          M * ‖a' - b'‖ := fun i ↦ by
      have hrew : (-M * (dFace i + s i * w₀ a' i)) - (-M * (dFace i + s i * w₀ b' i)) =
          -(M * (s i * (w₀ a' - w₀ b') i)) := by simp only [PiLp.sub_apply]; ring
      rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_pos hM_pos, hs_abs i, one_mul, ← hdiff_norm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (w₀ a' - w₀ b') i) hM_pos.le
    rw [abs_le]; refine ⟨?_, ?_⟩
    · have hle : ψ b' ≤ ψ a' + M * ‖a' - b'‖ := Finset.sup'_le hne_univ _ fun i hi ↦ by
        linarith [(abs_le.1 (hcoord_lip i)).1,
          Finset.le_sup' (fun j ↦ -M * (dFace j + s j * w₀ a' j)) hi]
      linarith
    · have hle : ψ a' ≤ ψ b' + M * ‖a' - b'‖ := Finset.sup'_le hne_univ _ fun i hi ↦ by
        linarith [(abs_le.1 (hcoord_lip i)).2,
          Finset.le_sup' (fun j ↦ -M * (dFace j + s j * w₀ b' j)) hi]
      linarith

/-- Every nondegenerate open axis-aligned box `∏ᵢ (aᵢ, bᵢ)` in `ℝ^d` (`0 < d`, `∀ i, a i < b i`) is
a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_boxDomain {d : ℕ} (hd : 0 < d) {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) :
    IsBoundedLipschitzDomain (TauCeti.PDE.boxDomain a b : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [isBoundedLipschitzDomain_iff]
  have hne_univ : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let δ : ℝ := Finset.univ.inf' hne_univ fun i ↦ b i - a i
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne_univ).2 fun i _ ↦ sub_pos.2 (hab i)
  have hδ_le : ∀ i : Fin d, δ ≤ b i - a i := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  let M : ℝ := Real.sqrt d
  have hM_pos : 0 < M := Real.sqrt_pos.2 hd_pos
  have hM_one_le : 1 ≤ M := by
    dsimp only [M]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hM_sq : M ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
  let r₀ : ℝ := δ / (12 * M)
  have hr₀_pos : 0 < r₀ := div_pos hδ_pos (by positivity)
  refine ⟨isBounded_boxDomain a b, r₀, M, ?_⟩
  rw [hasLipschitzBoundary_iff]
  refine ⟨hd, hr₀_pos, hM_pos, (TauCeti.PDE.boxDomain a b).isOpen, fun z hz ↦ ?_⟩
  rcases (mem_frontier_boxDomain_iff hab).1 hz with ⟨hz_mem, i₀, hi₀⟩
  let s : Fin d → ℝ := fun i ↦ if z i ≤ (a i + b i) / 2 then 1 else -1
  let dFace : Fin d → ℝ := fun i ↦ if z i ≤ (a i + b i) / 2 then z i - a i else b i - z i
  have hs_sq : ∀ i, (s i) ^ 2 = 1 := fun i ↦ by dsimp only [s]; split_ifs <;> norm_num
  have hs_mul : ∀ i, s i * s i = 1 := fun i ↦ by linear_combination hs_sq i
  have hs_abs : ∀ i, |s i| = 1 := fun i ↦ by dsimp only [s]; split_ifs <;> norm_num
  have hdFace_nonneg : ∀ i, 0 ≤ dFace i := fun i ↦ by
    have hzi := hz_mem i; dsimp only [dFace]; split_ifs <;> linarith [hzi.1, hzi.2]
  have hdFace_i₀ : dFace i₀ = 0 := by
    have hab₀ := hab i₀; dsimp only [dFace]; split_ifs <;> rcases hi₀ with hza | hzb <;> linarith
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ s i / M
  have hu_norm : ‖u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg u) zero_le_one, EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin d, ‖u i‖ ^ 2 = ∑ _i : Fin d, (1 / (d : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        change ‖s i / M‖ ^ 2 = 1 / (d : ℝ)
        rw [Real.norm_eq_abs, sq_abs, div_pow, hs_sq i, hM_sq]
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hd_pos.ne', one_pow]
  let e_last : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ)
  have he_norm : ‖e_last‖ = 1 := by simp [e_last]
  let Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    Submodule.reflection (ℝ ∙ (u - e_last))ᗮ
  have hQsymm_e : Q.symm e_last = u := by
    rw [← Submodule.reflection_sub (hu_norm.trans he_norm.symm), Q.symm_apply_apply]
  let w₀ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) :=
    fun y' ↦ Q.symm (@euclideanSplitJoin d y' 0)
  let ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ :=
    fun y' ↦ Finset.univ.sup' hne_univ fun i ↦ -M * (dFace i + s i * w₀ y' i)
  let C : BoundaryGraphChart d := { center := z, rotation := Q, profile := ψ }
  obtain ⟨hψ0, hψ_lip⟩ :=
    boxProfile_zero_and_lipschitz hd hne_univ hM_pos hs_abs hdFace_nonneg hdFace_i₀ Q
  refine ⟨C, rfl, hψ0, hψ_lip, ?_⟩
  have hcyl_rel : ∀ y ∈ boundaryCylinder d r₀ M,
      (C.fromCoord y ∈ (TauCeti.PDE.boxDomain a b : Set (EuclideanSpace ℝ (Fin d))) ↔
        ψ (tangentialCoord y) < verticalCoord y) ∧
      (C.fromCoord y ∈ frontier (TauCeti.PDE.boxDomain a b : Set (EuclideanSpace ℝ (Fin d))) ↔
        verticalCoord y = ψ (tangentialCoord y)) := by
    intro y hy
    rcases mem_boundaryCylinder.1 hy with ⟨hy'_lt, hyd_lt⟩
    have hy_split : @euclideanSplitJoin d (tangentialCoord y) (verticalCoord y) = y :=
      euclideanSplitJoin_tangentialCoord_verticalCoord y
    set y' := tangentialCoord y
    set yd := verticalCoord y
    have hy_decomp : Q.symm y = w₀ y' + yd • u := by
      conv_lhs => rw [← hy_split]
      rw [euclideanSplitJoin_eq_add_smul_single hd y' yd, map_add, map_smul, hQsymm_e]
    have hw₀_norm : ‖w₀ y'‖ < r₀ := by
      have hnorm_eq : ‖w₀ y'‖ = ‖y'‖ := by
        dsimp only [w₀]
        rw [Q.symm.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          norm_sq_euclideanSplitJoin hd]; ring
      rwa [hnorm_eq]
    have hyd_div : |yd| / M < 4 * r₀ := by
      rw [div_lt_iff₀ hM_pos]; exact lt_of_lt_of_le hyd_lt (by nlinarith [hM_one_le, hr₀_pos])
    have hMr₀_eq : M * r₀ = δ / 12 := by dsimp only [r₀]; field_simp [hM_pos.ne']
    have hr₀_le : r₀ ≤ δ / 12 := by
      linarith [mul_le_mul_of_nonneg_right hM_one_le hr₀_pos.le]
    let Δ : Fin d → ℝ := fun i ↦ s i * w₀ y' i + yd / M
    have hfrom_coord : ∀ i : Fin d, C.fromCoord y i = z i + s i * Δ i := fun i ↦ by
      rw [BoundaryGraphChart.fromCoord_apply, PiLp.add_apply]
      change z i + (Q.symm y) i = z i + s i * (s i * w₀ y' i + yd / M)
      rw [hy_decomp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change z i + (w₀ y' i + yd * (s i / M)) = z i + s i * (s i * w₀ y' i + yd / M)
      calc
        z i + (w₀ y' i + yd * (s i / M))
            = z i + ((s i * s i) * w₀ y' i + s i * (yd / M)) := by rw [hs_mul i]; ring
        _ = z i + s i * (s i * w₀ y' i + yd / M) := by ring
    have hΔ_lt : ∀ i : Fin d, Δ i < (b i - a i) / 2 := fun i ↦ by
      have hw_i : |w₀ y' i| < r₀ := (PiLp.norm_apply_le (w₀ y') i).trans_lt hw₀_norm
      have htri : |s i * w₀ y' i + yd / M| ≤ |s i * w₀ y' i| + |yd / M| := abs_add_le _ _
      rw [abs_mul, hs_abs i, one_mul, abs_div, abs_of_pos hM_pos] at htri
      linarith [le_abs_self (Δ i), hδ_le i]
    have hcoord_iff : ∀ i : Fin d,
        ((a i < C.fromCoord y i ∧ C.fromCoord y i < b i) ↔
          -M * (dFace i + s i * w₀ y' i) < yd) ∧
        ((a i ≤ C.fromCoord y i ∧ C.fromCoord y i ≤ b i) ↔
          -M * (dFace i + s i * w₀ y' i) ≤ yd) ∧
        ((C.fromCoord y i = a i ∨ C.fromCoord y i = b i) ↔
          -M * (dFace i + s i * w₀ y' i) = yd) := fun i ↦ by
      obtain ⟨hlt_i, hle_i, heq_i⟩ := boxCoord_shift_iff (z_i := z i) (hΔ_lt i)
      rw [hfrom_coord i]
      have hlin : (dFace i + Δ i) * M = yd - (-M * (dFace i + s i * w₀ y' i)) := by
        dsimp only [Δ]; rw [add_mul, add_mul, div_mul_cancel₀ _ hM_pos.ne']; ring
      refine ⟨hlt_i.trans ?_, hle_i.trans ?_, heq_i.trans ?_⟩
      · rw [← mul_pos_iff_of_pos_right hM_pos, hlin, sub_pos]
      · rw [← mul_nonneg_iff_of_pos_right hM_pos, hlin, sub_nonneg]
      · exact ⟨fun h0 ↦ by have hm0 : (dFace i + Δ i) * M = 0 := by rw [h0, zero_mul]
                           linarith,
          fun h0 ↦ (mul_eq_zero.1 (by linarith : (dFace i + Δ i) * M = 0)).resolve_right
            hM_pos.ne'⟩
    constructor
    · rw [SetLike.mem_coe, TauCeti.PDE.mem_boxDomain]; dsimp only [ψ]
      rw [Finset.sup'_lt_iff hne_univ]
      exact ⟨fun h i _ ↦ (hcoord_iff i).1.1 (h i),
        fun h i ↦ (hcoord_iff i).1.2 (h i (Finset.mem_univ i))⟩
    · rw [mem_frontier_boxDomain_iff hab]; dsimp only [ψ]
      constructor
      · rintro ⟨hcl, i₁, hi₁⟩
        refine le_antisymm ?_
          (Finset.sup'_le hne_univ _ fun j _ ↦ (hcoord_iff j).2.1.1 (hcl j))
        rw [← (hcoord_iff i₁).2.2.1 hi₁]
        exact Finset.le_sup' (fun j ↦ -M * (dFace j + s j * w₀ y' j)) (Finset.mem_univ i₁)
      · intro heq_yd
        refine ⟨fun j ↦ (hcoord_iff j).2.1.2 ?_, ?_⟩
        · rw [heq_yd]
          exact Finset.le_sup' (fun k ↦ -M * (dFace k + s k * w₀ y' k)) (Finset.mem_univ j)
        · obtain ⟨i₁, _, hi₁⟩ :=
            Finset.exists_mem_eq_sup' hne_univ (fun k ↦ -M * (dFace k + s k * w₀ y' k))
          exact ⟨i₁, (hcoord_iff i₁).2.2.2 (heq_yd.trans hi₁).symm⟩
  rw [BoundaryGraphChart.matchesCylinder_iff]
  exact ⟨Set.ext fun y ↦ ⟨fun ⟨hm, hy⟩ ↦ ⟨hy, (hcyl_rel y hy).1.1 (C.mem_image_toCoord.1 hm)⟩,
      fun ⟨hy, hlt⟩ ↦ ⟨C.mem_image_toCoord.2 ((hcyl_rel y hy).1.2 hlt), hy⟩⟩,
    Set.ext fun y ↦ ⟨fun ⟨hm, hy⟩ ↦ ⟨hy, (hcyl_rel y hy).2.1 (C.mem_image_toCoord.1 hm)⟩,
      fun ⟨hy, heq⟩ ↦ ⟨C.mem_image_toCoord.2 ((hcyl_rel y hy).2.2 heq), hy⟩⟩⟩

/-- For every positive dimension `0 < d`, the open unit cube `(0, 1)^d` is a bounded Lipschitz
domain. -/
theorem isBoundedLipschitzDomain_unitCube {d : ℕ} (hd : 0 < d) :
    IsBoundedLipschitzDomain (unitCube d : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [unitCube_def]; exact isBoundedLipschitzDomain_boxDomain hd fun _ ↦ zero_lt_one

end BoxGeometry

/-! ### 2. Classical `C¹` Lifting into `W^{1,2}(Ω)` and `L²(∂Ω)` Frontier Trace Density -/

section ContDiffLiftingAndTraceDensity

private lemma memLp_of_isBounded_contDiff {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) :
    MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  hf.continuous.continuousOn.memLp_restrict_of_subset_isCompact
    hbdd.isCompact_closure Ω.isOpen.measurableSet subset_closure 2

private lemma memLp_gradient_of_isBounded_contDiff {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) :
    MemLp (∇ f) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (hf.continuous_gradient one_ne_zero).continuousOn.memLp_restrict_of_subset_isCompact
    hbdd.isCompact_closure Ω.isOpen.measurableSet subset_closure 2

/-- Canonical lifting of a globally `C¹` function `f : ℝ^d → ℝ` to the Hilbert Sobolev space
`W^{1,2}(Ω)` on any metrically bounded open domain `Ω ⊆ ℝ^d`. -/
def w1pOfContDiff {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 1 f) :
    TauCeti.W1p volume Ω 2 :=
  let hv := memLp_of_isBounded_contDiff Ω hbdd hf
  let hg := memLp_gradient_of_isBounded_contDiff Ω hbdd hf
  TauCeti.W1p.mk (hv.toLp f) (hg.toLp (∇ f)) <|
    ((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
        hf.contDiffOn).congr_ae hv.coeFn_toLp.symm).congr_ae_deriv <| by
      filter_upwards [hg.coeFn_toLp] with x hx; rw [hx]

/-- Almost everywhere on `Ω`, the value component of `w1pOfContDiff Ω hbdd f hf` agrees with `f`. -/
theorem value_w1pOfContDiff_ae {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 1 f) :
    TauCeti.W1p.value (w1pOfContDiff Ω hbdd f hf) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f := by
  rw [w1pOfContDiff, TauCeti.W1p.value_mk]
  exact (memLp_of_isBounded_contDiff Ω hbdd hf).coeFn_toLp

/-- Almost everywhere on `Ω`, the weak gradient of `w1pOfContDiff Ω hbdd f hf` agrees with the
classical gradient `∇ f`. -/
theorem gradient_w1pOfContDiff_ae {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 1 f) :
    TauCeti.W1p.gradient (w1pOfContDiff Ω hbdd f hf) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] ∇ f := by
  rw [w1pOfContDiff, TauCeti.W1p.gradient_mk]
  exact (memLp_gradient_of_isBounded_contDiff Ω hbdd hf).coeFn_toLp

@[simp, grind =] theorem w1pOfContDiff_zero {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    w1pOfContDiff Ω hbdd (0 : EuclideanSpace ℝ (Fin d) → ℝ) contDiff_const = 0 := by
  have h0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  refine TauCeti.W1p.ext_value ?_; rw [h0]
  exact Lp.ext ((value_w1pOfContDiff_ae Ω hbdd 0 contDiff_const).trans (Lp.coeFn_zero ℝ 2 _).symm)

/-- `w1pOfContDiff` preserves pointwise addition of `C¹` functions. -/
theorem w1pOfContDiff_add {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    w1pOfContDiff Ω hbdd (f + g) (hf.add hg) =
      w1pOfContDiff Ω hbdd f hf + w1pOfContDiff Ω hbdd g hg := by
  have hval : TauCeti.W1p.value (w1pOfContDiff Ω hbdd f hf + w1pOfContDiff Ω hbdd g hg) =
      TauCeti.W1p.value (w1pOfContDiff Ω hbdd f hf) +
        TauCeti.W1p.value (w1pOfContDiff Ω hbdd g hg) := by
    rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  refine TauCeti.W1p.ext_value ?_; rw [hval]; refine Lp.ext ?_
  filter_upwards [value_w1pOfContDiff_ae Ω hbdd (f + g) (hf.add hg),
    Lp.coeFn_add (TauCeti.W1p.value (w1pOfContDiff Ω hbdd f hf))
      (TauCeti.W1p.value (w1pOfContDiff Ω hbdd g hg)),
    value_w1pOfContDiff_ae Ω hbdd f hf,
    value_w1pOfContDiff_ae Ω hbdd g hg] with x hfg hadd hfx hgx
  rw [hfg, Pi.add_apply, hadd, Pi.add_apply, hfx, hgx]

/-- `w1pOfContDiff` commutes with real scalar multiplication of `C¹` functions. -/
theorem w1pOfContDiff_smul {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 1 f) :
    w1pOfContDiff Ω hbdd (c • f) (hf.const_smul c) = c • w1pOfContDiff Ω hbdd f hf := by
  have hval : TauCeti.W1p.value (c • w1pOfContDiff Ω hbdd f hf) =
      c • TauCeti.W1p.value (w1pOfContDiff Ω hbdd f hf) := by
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
  refine TauCeti.W1p.ext_value ?_; rw [hval]; refine Lp.ext ?_
  filter_upwards [value_w1pOfContDiff_ae Ω hbdd (c • f) (hf.const_smul c),
    Lp.coeFn_smul c (TauCeti.W1p.value (w1pOfContDiff Ω hbdd f hf)),
    value_w1pOfContDiff_ae Ω hbdd f hf] with x hcf hsmul hfx
  rw [hcf, Pi.smul_apply, hsmul, Pi.smul_apply, hfx]

/-- `w1pOfContDiff` preserves pointwise subtraction of `C¹` functions. -/
theorem w1pOfContDiff_sub {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    w1pOfContDiff Ω hbdd (f - g) (hf.sub hg) =
      w1pOfContDiff Ω hbdd f hf - w1pOfContDiff Ω hbdd g hg := by
  have hval : TauCeti.W1p.value (w1pOfContDiff Ω hbdd f hf - w1pOfContDiff Ω hbdd g hg) =
      TauCeti.W1p.value (w1pOfContDiff Ω hbdd f hf) -
        TauCeti.W1p.value (w1pOfContDiff Ω hbdd g hg) := by
    rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  refine TauCeti.W1p.ext_value ?_; rw [hval]; refine Lp.ext ?_
  filter_upwards [value_w1pOfContDiff_ae Ω hbdd (f - g) (hf.sub hg),
    Lp.coeFn_sub (TauCeti.W1p.value (w1pOfContDiff Ω hbdd f hf))
      (TauCeti.W1p.value (w1pOfContDiff Ω hbdd g hg)),
    value_w1pOfContDiff_ae Ω hbdd f hf,
    value_w1pOfContDiff_ae Ω hbdd g hg] with x hfg hsub hfx hgx
  rw [hfg, Pi.sub_apply, hsub, Pi.sub_apply, hfx, hgx]

/-- On any bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), the Euclidean frontier trace of
`w1pOfContDiff Ω hΩ.isBounded f hf` agrees `σ_∂`-almost everywhere with `f`. -/
theorem frontierTrace_w1pOfContDiff_ae {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 1 f) :
    TauCeti.PDE.frontierTraceEuclidL hd hΩ
      (w1pOfContDiff Ω
        (PaperLib.Analysis.Sobolev.isBounded_of_isBoundedLipschitzDomain hΩ) f hf) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] f :=
  TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ hf.continuous.continuousOn
    (value_w1pOfContDiff_ae Ω
      (PaperLib.Analysis.Sobolev.isBounded_of_isBoundedLipschitzDomain hΩ) f hf)

/-- On any bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), if a `C¹` function `f` vanishes everywhere
on `frontier Ω`, then `w1pOfContDiff Ω hΩ.isBounded f hf` belongs to `W^{1,2}_0(Ω)`. -/
theorem w1pOfContDiff_mem_w1p0Submodule_of_eq_zero {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 1 f)
    (hf0 : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))), f x = 0) :
    w1pOfContDiff Ω
      (PaperLib.Analysis.Sobolev.isBounded_of_isBoundedLipschitzDomain hΩ) f hf ∈
        TauCeti.w1p0Submodule volume Ω 2 := by
  rw [TauCeti.PDE.mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero hd hΩ]
  let σ := TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hmem_fr : ∀ᵐ x ∂σ, x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    dsimp only [σ]; rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  refine Lp.ext ?_
  filter_upwards [frontierTrace_w1pOfContDiff_ae hd hΩ f hf, hmem_fr,
    Lp.coeFn_zero ℝ 2 σ] with x htr hxfr hz0
  rw [htr, hf0 x hxfr, hz0, Pi.zero_apply]

/-- On every bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), the Euclidean frontier trace operator
`TauCeti.PDE.frontierTraceEuclidL hd hΩ : W^{1,2}(Ω) →L[ℝ] L²(∂Ω, σ_∂)` has dense range. -/
theorem denseRange_frontierTraceEuclidL {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    DenseRange (TauCeti.PDE.frontierTraceEuclidL hd hΩ) := by
  let σ := TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hfin : IsFiniteMeasure σ := ⟨by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
    have hlt := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
    rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet,
      inter_self] at hlt⟩
  let T := TauCeti.PDE.frontierTraceEuclidL hd hΩ
  let K : Submodule ℝ (Lp ℝ 2 σ) := LinearMap.range T.toLinearMap
  change Dense (K : Set (Lp ℝ 2 σ))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro w hw
  have hw_int : Integrable (w : EuclideanSpace ℝ (Fin d) → ℝ) σ :=
    (Lp.memLp w).integrable one_le_two
  refine Lp.eq_zero_iff_ae_eq_zero.mpr <|
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hw_int.locallyIntegrable fun g hg _hcpt ↦ ?_
  let u := w1pOfContDiff Ω
    (PaperLib.Analysis.Sobolev.isBounded_of_isBoundedLipschitzDomain hΩ) g (hg.of_le (by simp))
  have hinner : ⟪T u, w⟫_ℝ = 0 := (Submodule.mem_orthogonal K w).mp hw (T u) ⟨u, rfl⟩
  rw [L2.inner_def] at hinner
  have hae : (fun x ↦ g x • (w : EuclideanSpace ℝ (Fin d) → ℝ) x) =ᵐ[σ]
      fun x ↦ ⟪(T u : EuclideanSpace ℝ (Fin d) → ℝ) x,
        (w : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ := by
    filter_upwards [frontierTrace_w1pOfContDiff_ae hd hΩ g (hg.of_le (by simp))] with x hx
    rw [smul_eq_mul, Real.inner_apply, hx]
  exact (integral_congr_ae hae).trans hinner

end ContDiffLiftingAndTraceDensity

/-! ### 3. Uniform Grid `Ω_h`, Discrete Maximum Norm, and Interior/Boundary Error Metrics -/

section UniformGridAndErrors

/-- Point `(idx_0 / N, …, idx_{d-1} / N) ∈ ℝ^d` of the uniform Cartesian grid `Ω_h` with `N`
subdivisions per coordinate axis (`h = 1 / N`). -/
def gridPoint {d : ℕ} (N : ℕ) (idx : Fin d → Fin (N + 1)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ((idx i : ℕ) : ℝ) / (N : ℝ)
/-- Definitional unfolding of `gridPoint`. -/
theorem gridPoint_def {d : ℕ} (N : ℕ) (idx : Fin d → Fin (N + 1)) :
    gridPoint N idx = WithLp.toLp 2 fun i ↦ ((idx i : ℕ) : ℝ) / (N : ℝ) := by rfl
@[simp, grind =] theorem gridPoint_apply {d : ℕ} (N : ℕ) (idx : Fin d → Fin (N + 1)) (i : Fin d) :
    gridPoint N idx i = ((idx i : ℕ) : ℝ) / (N : ℝ) := by rfl

/-- For `0 < N`, every coordinate of `gridPoint N idx` lies in `[0, 1]`. -/
theorem gridPoint_mem_Icc {d N : ℕ} (hN : 0 < N) (idx : Fin d → Fin (N + 1)) (i : Fin d) :
    gridPoint N idx i ∈ Set.Icc 0 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hle : (idx i : ℕ) ≤ N := Nat.lt_succ_iff.1 (idx i).isLt
  rw [gridPoint_apply, Set.mem_Icc]
  exact ⟨div_nonneg (Nat.cast_nonneg _) hN_pos.le, (div_le_one hN_pos).2 (by exact_mod_cast hle)⟩

/-- For `0 < N`, the multi-index parametrization `gridPoint N` is injective. -/
theorem injective_gridPoint {d N : ℕ} (hN : 0 < N) :
    Function.Injective (@gridPoint d N) := by
  intro idx₁ idx₂ h
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  funext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) h
  simp only [gridPoint_apply, div_left_inj₀ hN_ne, Nat.cast_inj] at hi
  exact Fin.ext hi

/-- Finite vertex set `Ω_h = {i / N : 0 ≤ i ≤ N}^d` of the uniform Cartesian grid on `[0, 1]^d`. -/
def gridVertices (d N : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.image (gridPoint N)
/-- Definitional unfolding of `gridVertices`. -/
theorem gridVertices_def (d N : ℕ) : gridVertices d N = Finset.univ.image (gridPoint N) := by rfl
@[simp, grind =] theorem mem_gridVertices_iff {d N : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ gridVertices d N ↔ ∃ idx : Fin d → Fin (N + 1), gridPoint N idx = x := by
  simp [gridVertices_def]

/-- Every `gridPoint N idx` belongs to `gridVertices d N`. -/
theorem gridPoint_mem_gridVertices {d N : ℕ} (idx : Fin d → Fin (N + 1)) :
    gridPoint N idx ∈ gridVertices d N := mem_gridVertices_iff.2 ⟨idx, rfl⟩

/-- For `0 < N`, the uniform grid `Ω_h` has exactly `(N + 1)^d` vertices. -/
theorem card_gridVertices {d N : ℕ} (hN : 0 < N) :
    (gridVertices d N).card = (N + 1) ^ d := by
  rw [gridVertices_def, Finset.card_image_of_injective _ (injective_gridPoint hN),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- For `0 < N`, every vertex in `gridVertices d N` lies in `closure (unitCube d) = [0, 1]^d`. -/
theorem subset_closure_unitCube_of_mem_gridVertices {d N : ℕ} (hN : 0 < N)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ gridVertices d N) :
    x ∈ closure (unitCube d : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [closure_unitCube_eq, mem_ofPred_eq]
  obtain ⟨idx, rfl⟩ := mem_gridVertices_iff.1 hx
  exact gridPoint_mem_Icc hN idx

/-- Interior grid vertex set `Ω ∩ Ω_h = {x ∈ Ω_h : ∀ i, 0 < x_i < 1}`. -/
def interiorGridVertices (d N : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (gridVertices d N).filter fun x ↦ ∀ i, 0 < x i ∧ x i < 1
/-- Definitional unfolding of `interiorGridVertices`. -/
theorem interiorGridVertices_def (d N : ℕ) :
    interiorGridVertices d N = (gridVertices d N).filter fun x ↦ ∀ i, 0 < x i ∧ x i < 1 := by rfl
@[simp, grind =] theorem mem_interiorGridVertices_iff {d N : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ interiorGridVertices d N ↔
      x ∈ gridVertices d N ∧ x ∈ (unitCube d : Set (EuclideanSpace ℝ (Fin d))) := by
  simp [interiorGridVertices_def, Set.mem_Ioo]

/-- For `0 < N`, the interior test grid `Ω ∩ Ω_h` has exactly `(N - 1)^d` vertices. -/
theorem card_interiorGridVertices {d N : ℕ} (hN : 0 < N) :
    (interiorGridVertices d N).card = (N - 1) ^ d := by
  let emb : (Fin d → Fin (N - 1)) → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ gridPoint N fun i ↦ ⟨(j i : ℕ) + 1, by have := (j i).isLt; omega⟩
  have hemb_inj : Function.Injective emb := fun j₁ j₂ h ↦ funext fun i ↦ by
    have hi := congrArg (fun f : Fin d → Fin (N + 1) ↦ (f i : ℕ)) (injective_gridPoint hN h)
    dsimp only at hi; exact Fin.ext (by omega)
  have himg : interiorGridVertices d N = Finset.univ.image emb := by
    ext x; rw [mem_interiorGridVertices_iff, Finset.mem_image]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
    constructor
    · rintro ⟨hx_grid, hx_in⟩
      obtain ⟨idx, rfl⟩ := mem_gridVertices_iff.1 hx_grid
      rw [SetLike.mem_coe, mem_unitCube_iff] at hx_in
      have hidx_bounds : ∀ i : Fin d, 0 < (idx i : ℕ) ∧ (idx i : ℕ) < N := fun i ↦ by
        obtain ⟨hlo, hhi⟩ := hx_in i
        rw [gridPoint_apply, div_pos_iff_of_pos_right hN_pos] at hlo
        rw [gridPoint_apply, div_lt_one hN_pos] at hhi
        exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      refine ⟨fun i ↦ ⟨(idx i : ℕ) - 1, by have := hidx_bounds i; omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [emb]; congr 1; funext i; ext; dsimp only; have := (hidx_bounds i).1; omega
    · rintro ⟨j, _, rfl⟩
      refine ⟨gridPoint_mem_gridVertices _, ?_⟩
      rw [SetLike.mem_coe, mem_unitCube_iff]; intro i
      have hj_lt : (j i : ℕ) + 1 < N := by have := (j i).isLt; omega
      dsimp only [emb]
      rw [gridPoint_apply, Set.mem_Ioo, div_pos_iff_of_pos_right hN_pos, div_lt_one hN_pos]
      exact ⟨by positivity, by exact_mod_cast hj_lt⟩
  rw [himg, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

/-- Whenever `2 ≤ N`, the interior test grid `Ω ∩ Ω_h` is nonempty in every dimension `d`. -/
theorem nonempty_interiorGridVertices {d N : ℕ} (hN : 2 ≤ N) :
    (interiorGridVertices d N).Nonempty := by
  let idx : Fin d → Fin (N + 1) := fun _ ↦ ⟨1, by omega⟩
  refine ⟨gridPoint N idx, mem_interiorGridVertices_iff.2 ⟨gridPoint_mem_gridVertices idx, ?_⟩⟩
  rw [SetLike.mem_coe, mem_unitCube_iff]; intro i
  have hN_gt_one : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  simp only [gridPoint_apply, idx, Nat.cast_one, Set.mem_Ioo]
  exact ⟨div_pos one_pos hN_pos, (div_lt_one hN_pos).2 hN_gt_one⟩

/-- At the paper's benchmark resolution `N = 64` (`h = 2⁻⁶`), `interiorGridVertices d 64` is
nonempty in every dimension `d`. -/
theorem nonempty_interiorGridVertices_sixtyFour (d : ℕ) :
    (interiorGridVertices d 64).Nonempty :=
  nonempty_interiorGridVertices (by omega)

/-- Boundary grid vertex set `Γ ∩ Ω_h = {x ∈ Ω_h : (∀ i, 0 ≤ x_i ≤ 1) ∧ ∃ i, x_i ∈ {0, 1}}`. -/
def boundaryGridVertices (d N : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (gridVertices d N).filter fun x ↦ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∃ i, x i = 0 ∨ x i = 1
/-- Definitional unfolding of `boundaryGridVertices`. -/
theorem boundaryGridVertices_def (d N : ℕ) :
    boundaryGridVertices d N =
      (gridVertices d N).filter fun x ↦ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∃ i, x i = 0 ∨ x i = 1 := by
  rfl
@[simp, grind =] theorem mem_boundaryGridVertices_iff {d N : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ boundaryGridVertices d N ↔
      x ∈ gridVertices d N ∧ x ∈ frontier (unitCube d : Set (EuclideanSpace ℝ (Fin d))) := by
  simp [boundaryGridVertices_def, mem_frontier_unitCube_iff, Set.mem_Icc]

/-- For every positive dimension `0 < d`, the boundary test grid `Γ ∩ Ω_h` is nonempty. -/
theorem nonempty_boundaryGridVertices {d N : ℕ} (hd : 0 < d) :
    (boundaryGridVertices d N).Nonempty := by
  refine ⟨gridPoint N 0, mem_boundaryGridVertices_iff.2 ⟨gridPoint_mem_gridVertices 0, ?_⟩⟩
  rw [mem_frontier_unitCube_iff]
  exact ⟨fun i ↦ by simp, ⟨⟨0, hd⟩, Or.inl (by simp)⟩⟩

/-- The interior test grid `Ω ∩ Ω_h` and the boundary test grid `Γ ∩ Ω_h` are disjoint. -/
theorem disjoint_interiorGridVertices_boundaryGridVertices (d N : ℕ) :
    Disjoint (interiorGridVertices d N) (boundaryGridVertices d N) := by
  rw [Finset.disjoint_left]; intro x hx_in hx_bd
  exact (mem_boundaryGridVertices_iff.1 hx_bd).2.2
    ((unitCube d).isOpen.interior_eq.symm ▸ (mem_interiorGridVertices_iff.1 hx_in).2)

/-- For `0 < N`, `interiorGridVertices d N` and `boundaryGridVertices d N` partition
`gridVertices d N`. -/
theorem interiorGridVertices_union_boundaryGridVertices {d N : ℕ} (hN : 0 < N) :
    interiorGridVertices d N ∪ boundaryGridVertices d N = gridVertices d N := by
  ext x; rw [Finset.mem_union, mem_interiorGridVertices_iff, mem_boundaryGridVertices_iff]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
  by_cases hin : x ∈ (unitCube d : Set (EuclideanSpace ℝ (Fin d)))
  · exact Or.inl ⟨hx, hin⟩
  · refine Or.inr ⟨hx, subset_closure_unitCube_of_mem_gridVertices hN hx, ?_⟩
    rwa [(unitCube d).isOpen.interior_eq]

/-! #### Discrete Maximum Norm `‖v‖_{0,∞,h}` and Section 4 Error Metrics -/

/-- Discrete maximum norm `‖v‖_{0,∞,h} = max_{x ∈ E} |v(x)|` over a finite evaluation set `E`
(taking value `0` when `E` is empty). -/
def discreteMaxNorm {X : Type*} (E : Finset X) (v : X → ℝ) : ℝ :=
  if h : E.Nonempty then E.sup' h (fun x ↦ |v x|) else 0
/-- Definitional unfolding of `discreteMaxNorm`. -/
theorem discreteMaxNorm_def {X : Type*} (E : Finset X) (v : X → ℝ) :
    discreteMaxNorm E v = if h : E.Nonempty then E.sup' h (fun x ↦ |v x|) else 0 := by rfl
@[simp, grind =] theorem discreteMaxNorm_empty {X : Type*} (v : X → ℝ) :
    discreteMaxNorm (∅ : Finset X) v = 0 := by simp [discreteMaxNorm_def]

/-- On a nonempty finite set `E`, `discreteMaxNorm E v` equals `E.sup' h (fun x ↦ |v x|)`. -/
theorem discreteMaxNorm_of_nonempty {X : Type*} {E : Finset X} (h : E.Nonempty) (v : X → ℝ) :
    discreteMaxNorm E v = E.sup' h (fun x ↦ |v x|) := by simp [discreteMaxNorm_def, h]

/-- The discrete maximum norm is nonnegative for every finite set `E` and function `v`. -/
theorem discreteMaxNorm_nonneg {X : Type*} (E : Finset X) (v : X → ℝ) :
    0 ≤ discreteMaxNorm E v := by
  rw [discreteMaxNorm_def]; split_ifs with h
  · obtain ⟨x, hx⟩ := h; exact (abs_nonneg (v x)).trans (Finset.le_sup' (fun y ↦ |v y|) hx)
  · exact le_rfl

/-- Every sample `x ∈ E` satisfies `|v x| ≤ discreteMaxNorm E v`. -/
theorem abs_le_discreteMaxNorm {X : Type*} {E : Finset X} (v : X → ℝ) {x : X} (hx : x ∈ E) :
    |v x| ≤ discreteMaxNorm E v := by
  rw [discreteMaxNorm_of_nonempty ⟨x, hx⟩]; exact Finset.le_sup' (fun y ↦ |v y|) hx

/-- For `0 ≤ C`, `discreteMaxNorm E v ≤ C` if and only if `|v x| ≤ C` for all `x ∈ E`. -/
theorem discreteMaxNorm_le_iff {X : Type*} {E : Finset X} {v : X → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    discreteMaxNorm E v ≤ C ↔ ∀ x ∈ E, |v x| ≤ C := by
  rw [discreteMaxNorm_def]; split_ifs with h
  · exact Finset.sup'_le_iff h (fun x ↦ |v x|)
  · rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; simp [hC]

@[simp, grind =] theorem discreteMaxNorm_zero {X : Type*} (E : Finset X) :
    discreteMaxNorm E 0 = 0 := by
  refine le_antisymm ?_ (discreteMaxNorm_nonneg E 0); rw [discreteMaxNorm_le_iff le_rfl]; simp
@[simp, grind =] theorem discreteMaxNorm_neg {X : Type*} (E : Finset X) (v : X → ℝ) :
    discreteMaxNorm E (-v) = discreteMaxNorm E v := by
  simp only [discreteMaxNorm_def, Pi.neg_apply, abs_neg]

/-- Triangle inequality for `discreteMaxNorm`:
`‖u + v‖_{0,∞,h} ≤ ‖u‖_{0,∞,h} + ‖v‖_{0,∞,h}`. -/
theorem discreteMaxNorm_add_le {X : Type*} (E : Finset X) (u v : X → ℝ) :
    discreteMaxNorm E (u + v) ≤ discreteMaxNorm E u + discreteMaxNorm E v := by
  rw [discreteMaxNorm_le_iff (add_nonneg (discreteMaxNorm_nonneg E u) (discreteMaxNorm_nonneg E v))]
  intro x hx
  exact (abs_add_le (u x) (v x)).trans
    (add_le_add (abs_le_discreteMaxNorm u hx) (abs_le_discreteMaxNorm v hx))

/-- Subset monotonicity of `discreteMaxNorm`. -/
theorem discreteMaxNorm_mono_finset {X : Type*} {E₁ E₂ : Finset X} (hsub : E₁ ⊆ E₂)
    (v : X → ℝ) : discreteMaxNorm E₁ v ≤ discreteMaxNorm E₂ v := by
  rw [discreteMaxNorm_le_iff (discreteMaxNorm_nonneg E₂ v)]
  exact fun x hx ↦ abs_le_discreteMaxNorm v (hsub hx)

private lemma discreteMaxNorm_union {X : Type*} [DecidableEq X] (E₁ E₂ : Finset X) (v : X → ℝ) :
    discreteMaxNorm (E₁ ∪ E₂) v = max (discreteMaxNorm E₁ v) (discreteMaxNorm E₂ v) := by
  refine le_antisymm ?_ (max_le (discreteMaxNorm_mono_finset Finset.subset_union_left v)
    (discreteMaxNorm_mono_finset Finset.subset_union_right v))
  rw [discreteMaxNorm_le_iff (le_max_of_le_left (discreteMaxNorm_nonneg E₁ v))]
  intro x hx
  rcases Finset.mem_union.1 hx with hx₁ | hx₂
  · exact (abs_le_discreteMaxNorm v hx₁).trans (le_max_left _ _)
  · exact (abs_le_discreteMaxNorm v hx₂).trans (le_max_right _ _)

@[simp, grind =] theorem discreteMaxNorm_eq_zero_iff {X : Type*} {E : Finset X} {v : X → ℝ} :
    discreteMaxNorm E v = 0 ↔ ∀ x ∈ E, v x = 0 := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ le_antisymm ?_ (discreteMaxNorm_nonneg E v)⟩
  · exact abs_eq_zero.1 (le_antisymm ((abs_le_discreteMaxNorm v hx).trans_eq h) (abs_nonneg _))
  · rw [discreteMaxNorm_le_iff le_rfl]; intro x hx; simp [h x hx]

/-- Interior discrete absolute error `ℰ_a^{in} = ‖u - u_{dl}‖_{0,∞,h}` over `Ω ∩ Ω_h`. -/
def absErrorIn {d : ℕ} (N : ℕ) (u u_dl : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  discreteMaxNorm (interiorGridVertices d N) fun x ↦ u x - u_dl x
/-- Definitional unfolding of `absErrorIn`. -/
theorem absErrorIn_def {d : ℕ} (N : ℕ) (u u_dl : EuclideanSpace ℝ (Fin d) → ℝ) :
    absErrorIn N u u_dl = discreteMaxNorm (interiorGridVertices d N) fun x ↦ u x - u_dl x := by rfl

/-- Interior discrete relative error `ℰ_r^{in} = ‖(u - u_{dl}) / u‖_{0,∞,h}` over `Ω ∩ Ω_h`. -/
def relErrorIn {d : ℕ} (N : ℕ) (u u_dl : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  discreteMaxNorm (interiorGridVertices d N) fun x ↦ (u x - u_dl x) / u x
/-- Definitional unfolding of `relErrorIn`. -/
theorem relErrorIn_def {d : ℕ} (N : ℕ) (u u_dl : EuclideanSpace ℝ (Fin d) → ℝ) :
    relErrorIn N u u_dl =
      discreteMaxNorm (interiorGridVertices d N) fun x ↦ (u x - u_dl x) / u x := by rfl

/-- Boundary discrete absolute error `ℰ_a^{bd} = ‖u - u_{dl}‖_{0,∞,h}` over `Γ ∩ Ω_h`. -/
def absErrorBd {d : ℕ} (N : ℕ) (u u_dl : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  discreteMaxNorm (boundaryGridVertices d N) fun x ↦ u x - u_dl x
/-- Definitional unfolding of `absErrorBd`. -/
theorem absErrorBd_def {d : ℕ} (N : ℕ) (u u_dl : EuclideanSpace ℝ (Fin d) → ℝ) :
    absErrorBd N u u_dl = discreteMaxNorm (boundaryGridVertices d N) fun x ↦ u x - u_dl x := by rfl

/-- Boundary discrete relative error `ℰ_r^{bd} = ‖(u - u_{dl}) / u‖_{0,∞,h}` over `Γ ∩ Ω_h`. -/
def relErrorBd {d : ℕ} (N : ℕ) (u u_dl : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  discreteMaxNorm (boundaryGridVertices d N) fun x ↦ (u x - u_dl x) / u x
/-- Definitional unfolding of `relErrorBd`. -/
theorem relErrorBd_def {d : ℕ} (N : ℕ) (u u_dl : EuclideanSpace ℝ (Fin d) → ℝ) :
    relErrorBd N u u_dl =
      discreteMaxNorm (boundaryGridVertices d N) fun x ↦ (u x - u_dl x) / u x := by rfl

/-- Nonnegativity of `absErrorIn`. -/
theorem absErrorIn_nonneg {d : ℕ} (N : ℕ) (u u_dl : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ absErrorIn N u u_dl := discreteMaxNorm_nonneg _ _
/-- Nonnegativity of `relErrorIn`. -/
theorem relErrorIn_nonneg {d : ℕ} (N : ℕ) (u u_dl : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ relErrorIn N u u_dl := discreteMaxNorm_nonneg _ _
/-- Nonnegativity of `absErrorBd`. -/
theorem absErrorBd_nonneg {d : ℕ} (N : ℕ) (u u_dl : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ absErrorBd N u u_dl := discreteMaxNorm_nonneg _ _
/-- Nonnegativity of `relErrorBd`. -/
theorem relErrorBd_nonneg {d : ℕ} (N : ℕ) (u u_dl : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ relErrorBd N u u_dl := discreteMaxNorm_nonneg _ _

@[simp, grind =] theorem absErrorIn_self {d : ℕ} (N : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    absErrorIn N u u = 0 := by simp [absErrorIn_def]
@[simp, grind =] theorem relErrorIn_self {d : ℕ} (N : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    relErrorIn N u u = 0 := by simp [relErrorIn_def]
@[simp, grind =] theorem absErrorBd_self {d : ℕ} (N : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    absErrorBd N u u = 0 := by simp [absErrorBd_def]
@[simp, grind =] theorem relErrorBd_self {d : ℕ} (N : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    relErrorBd N u u = 0 := by simp [relErrorBd_def]

@[simp, grind =] theorem absErrorIn_eq_zero_iff {d N : ℕ} {u u_dl : EuclideanSpace ℝ (Fin d) → ℝ} :
    absErrorIn N u u_dl = 0 ↔ ∀ x ∈ interiorGridVertices d N, u x = u_dl x := by
  simp [absErrorIn_def, sub_eq_zero]

/-- When `u` is nonvanishing on `interiorGridVertices d N`, `relErrorIn N u u_dl = 0` if and only if
`u x = u_dl x` at every interior grid vertex `x ∈ Ω ∩ Ω_h`. -/
theorem relErrorIn_eq_zero_iff {d N : ℕ} {u u_dl : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ x ∈ interiorGridVertices d N, u x ≠ 0) :
    relErrorIn N u u_dl = 0 ↔ ∀ x ∈ interiorGridVertices d N, u x = u_dl x := by
  rw [relErrorIn_def, discreteMaxNorm_eq_zero_iff]
  refine ⟨fun h x hx ↦ sub_eq_zero.1 ((div_eq_zero_iff.1 (h x hx)).resolve_right (hu x hx)),
    fun h x hx ↦ by rw [h x hx, sub_self, zero_div]⟩

@[simp, grind =] theorem absErrorBd_eq_zero_iff {d N : ℕ} {u u_dl : EuclideanSpace ℝ (Fin d) → ℝ} :
    absErrorBd N u u_dl = 0 ↔ ∀ x ∈ boundaryGridVertices d N, u x = u_dl x := by
  simp [absErrorBd_def, sub_eq_zero]

/-- When `u` is nonvanishing on `boundaryGridVertices d N`, `relErrorBd N u u_dl = 0` if and only if
`u x = u_dl x` at every boundary grid vertex `x ∈ Γ ∩ Ω_h`. -/
theorem relErrorBd_eq_zero_iff {d N : ℕ} {u u_dl : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ x ∈ boundaryGridVertices d N, u x ≠ 0) :
    relErrorBd N u u_dl = 0 ↔ ∀ x ∈ boundaryGridVertices d N, u x = u_dl x := by
  rw [relErrorBd_def, discreteMaxNorm_eq_zero_iff]
  refine ⟨fun h x hx ↦ sub_eq_zero.1 ((div_eq_zero_iff.1 (h x hx)).resolve_right (hu x hx)),
    fun h x hx ↦ by rw [h x hx, sub_self, zero_div]⟩

/-- For `0 < N`, the discrete maximum error over the full grid `Ω_h` is the maximum of the interior
error `absErrorIn` and the boundary error `absErrorBd`. -/
theorem discreteMaxNorm_gridVertices_sub_eq_max {d N : ℕ} (hN : 0 < N)
    (u u_dl : EuclideanSpace ℝ (Fin d) → ℝ) :
    discreteMaxNorm (gridVertices d N) (fun x ↦ u x - u_dl x) =
      max (absErrorIn N u u_dl) (absErrorBd N u u_dl) := by
  rw [← interiorGridVertices_union_boundaryGridVertices hN, discreteMaxNorm_union,
    absErrorIn_def, absErrorBd_def]

end UniformGridAndErrors

end Papers.arxiv_2106_14348

end
