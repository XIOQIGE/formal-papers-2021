/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr Neighborhoods in
   Generalized Difference Sets", arXiv:2108.01302, https://arxiv.org/abs/2108.01302, DOI:
   https://doi.org/10.37236/10622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Papers.arxiv_2108_01302.FactorAlgebra
public import Papers.arxiv_2108_01302.FolnerDensity

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Mean Ergodic Theorem, Eigenfunctions, Almost-Periodic and Weak-Mixing Subspaces

Formalization of the unitary Mean Ergodic Theorem along Følner sequences (Theorem 3.2 and
Corollary 3.3), action eigenfunctions, the almost-periodic subspace `𝒜𝒫`, the weak-mixing subspace
`𝒲ℳ = 𝒜𝒫ᗮ`, bounded multiplication stability, and twisted Koopman unitary representations for
finite-index subgroups from Section 3 of John T. Griesmer,
*Bohr neighborhoods in generalized difference sets*
(`BohrNhoodsGeneralDiffs.tex`, lines 367–393).

## Main declarations

- **Mean Ergodic Theorem**:
  `norm_folnerAverage_le_bound`, `norm_folnerAverage_shift_sub_le`,
  `tendsto_folnerAverage_unitaryInvariantProjection`,
  `tendsto_folnerAverage_actionInvariantProjection`.
- **Eigenfunctions, `𝒜𝒫`, and `𝒲ℳ`**:
  `IsActionEigenfunction`, `isActionEigenfunction_def`, `isActionEigenfunction_iff`,
  `almostPeriodicSubspace`, `almostPeriodicSubspace_def`, `isClosed_almostPeriodicSubspace`,
  `instHasOrthogonalProjectionAlmostPeriodicSubspace`,
  `mem_almostPeriodicSubspace_of_isActionEigenfunction`,
  `almostPeriodicProjection`, `almostPeriodicProjection_def`, `almostPeriodicProjection_mem`,
  `almostPeriodicProjection_eq_self_iff`,
  `weakMixingSubspace`, `weakMixingSubspace_def`, `mem_weakMixingSubspace_iff`,
  `isClosed_weakMixingSubspace`, `mem_weakMixingSubspace_iff_forall_inner_eq_zero`,
  `almostPeriodicProjection_eq_zero_iff`, `sub_almostPeriodicProjection_mem_weakMixingSubspace`.
- **Invariance, bounded density, and twisted Koopman actions**:
  `koopmanUnitary_add`, `koopmanUnitary_neg_cancel`, `koopmanUnitary_star`, `inner_star_star_lp`,
  `almostPeriodicSubspace_le_of_eigenfunction`,
  `koopmanUnitary_mem_almostPeriodicSubspace`, `koopmanUnitary_mem_weakMixingSubspace`,
  `koopmanUnitary_almostPeriodicProjection_comm`,
  `IsActionEigenfunction.star_mem`, `star_mem_almostPeriodicSubspace`,
  `star_mem_weakMixingSubspace`, `actionInvariantSubspace_le_almostPeriodicSubspace`,
  `indicatorLpTwo_univ_mem_almostPeriodicSubspace`, `const_mem_almostPeriodicSubspace`,
  `exists_truncate_isActionEigenfunction`,
  `span_bounded_eigenfunctions_closure_eq_almostPeriodicSubspace`,
  `memLp_two_mul_top`, `mulLpTop`, `mulLpTop_apply`, `mulLpTop_coeFn`, `norm_mulLpTop_le`,
  `mul_mem_almostPeriodicSubspace_of_memLp_top`,
  `mul_mem_weakMixingSubspace_of_mem_almostPeriodicSubspace`,
  `mem_almostPeriodicSubspace_of_finiteDimensional_invariant`,
  `twistedKoopmanUnitary`, `twistedKoopmanUnitary_apply`,
  `unitaryInvariantSubspace_twistedKoopmanUnitary_le_almostPeriodicSubspace`.
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Pointwise symmDiff Topology

namespace Papers.arxiv_2108_01302

/-! ### 1. Mean Ergodic Theorem along Følner Sequences -/

section MeanErgodicTheorem

/-- Norm bound on Følner averages of a uniformly bounded family in a complex normed space. -/
theorem norm_folnerAverage_le_bound {G ℋ : Type*} [AddCommGroup G] [NormedAddCommGroup ℋ]
    [NormedSpace ℂ ℋ] {F : ℕ → Finset G} (hF : IsFolnerSeq F) {v : G → ℋ} {B : ℝ}
    (hv : ∀ g : G, ‖v g‖ ≤ B) (n : ℕ) :
    ‖(((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, v g‖ ≤ B := by
  have hpos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF.card_pos n)
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc ((F n).card : ℝ)⁻¹ * ‖∑ g ∈ F n, v g‖
      ≤ ((F n).card : ℝ)⁻¹ * ∑ _g ∈ F n, B :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ ↦ hv g))
          (inv_nonneg.mpr hpos.le)
    _ = B := by rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne']

/-- Shift-difference norm bound on Følner averages controlled by `|F n ∆ (h +ᵥ F n)| / |F n|`. -/
theorem norm_folnerAverage_shift_sub_le {G ℋ : Type*} [AddCommGroup G] [NormedAddCommGroup ℋ]
    [NormedSpace ℂ ℋ] [DecidableEq G] {F : ℕ → Finset G} (hF : IsFolnerSeq F) {v : G → ℋ} {B : ℝ}
    (hv : ∀ g : G, ‖v g‖ ≤ B) (h : G) (n : ℕ) :
    ‖(((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, (v (g + h) - v g)‖ ≤
      ((((F n) ∆ (h +ᵥ F n)).card : ℝ) / ((F n).card : ℝ)) * B := by
  have hpos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF.card_pos n)
  have hshift : ∑ g ∈ F n, v (g + h) = ∑ k ∈ h +ᵥ F n, v k :=
    Finset.sum_bij (fun g _ ↦ h + g) (fun g hg ↦ Finset.mem_vadd_finset.mpr ⟨g, hg, rfl⟩)
      (fun _ _ _ _ h1 ↦ add_left_cancel h1)
      (fun k hk ↦ by rcases Finset.mem_vadd_finset.mp hk with ⟨g, hg, rfl⟩; exact ⟨g, hg, rfl⟩)
      (fun g _ ↦ by rw [add_comm])
  have hsplit : ∑ g ∈ F n, (v (g + h) - v g) =
      (∑ k ∈ (h +ᵥ F n) \ F n, v k) - ∑ g ∈ F n \ (h +ᵥ F n), v g := by
    rw [Finset.sum_sub_distrib, hshift]
    have h1 := Finset.sum_sdiff (f := v) (Finset.inter_subset_left (s₁ := h +ᵥ F n) (s₂ := F n))
    have h2 := Finset.sum_sdiff (f := v) (Finset.inter_subset_left (s₁ := F n) (s₂ := h +ᵥ F n))
    rw [Finset.sdiff_inter_self_left] at h1 h2; rw [Finset.inter_comm] at h2
    rw [← h1, ← h2]; abel
  have hnorm : ‖∑ g ∈ F n, (v (g + h) - v g)‖ ≤ (((F n) ∆ (h +ᵥ F n)).card : ℝ) * B := by
    rw [hsplit]
    calc ‖(∑ k ∈ (h +ᵥ F n) \ F n, v k) - ∑ g ∈ F n \ (h +ᵥ F n), v g‖
        ≤ (∑ _k ∈ (h +ᵥ F n) \ F n, B) + ∑ _g ∈ F n \ (h +ᵥ F n), B :=
          (norm_sub_le _ _).trans (add_le_add
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hv k))
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ ↦ hv g)))
      _ = (((F n) ∆ (h +ᵥ F n)).card : ℝ) * B := by
          rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
          simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_add]; ring
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hpos.le)

/-- **Mean Ergodic Theorem along Følner sequences** (Theorem 3.2): for a unitary representation `U`
of `G` on a complex Hilbert space `ℋ`, Følner sequence `F`, and `x : ℋ`, the averages
`|F n|⁻¹ • ∑ g ∈ F n, U g x` converge in norm to `unitaryInvariantProjection U x`. -/
theorem tendsto_folnerAverage_unitaryInvariantProjection {G ℋ : Type*} [AddCommGroup G]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (U : Multiplicative G →* (ℋ ≃ₗᵢ[ℂ] ℋ)) {F : ℕ → Finset G} (hF : IsFolnerSeq F) (x : ℋ) :
    Tendsto (fun n ↦ (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, U (Multiplicative.ofAdd g) x)
      atTop (𝓝 (unitaryInvariantProjection U x)) := by
  classical
  let A (n : ℕ) (y : ℋ) : ℋ := (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n, U (Multiplicative.ofAdd g) y
  have hA_norm (n : ℕ) (y : ℋ) : ‖A n y‖ ≤ ‖y‖ :=
    norm_folnerAverage_le_bound hF (fun g ↦ ((U (Multiplicative.ofAdd g)).norm_map y).le) n
  have hA_add (n : ℕ) (y z : ℋ) : A n (y + z) = A n y + A n z := by
    simp only [A, map_add, Finset.sum_add_distrib, smul_add]
  have hA_smul (n : ℕ) (c : ℂ) (y : ℋ) : A n (c • y) = c • A n y := by
    simp only [A, map_smul, ← Finset.smul_sum]; rw [smul_comm]
  let I : Submodule ℂ ℋ := unitaryInvariantSubspace U
  let D : Submodule ℂ ℋ :=
    Submodule.span ℂ {v : ℋ | ∃ (h : G) (y : ℋ), v = U (Multiplicative.ofAdd h) y - y}
  have hI_orth_le : Iᗮ ≤ D.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    refine Submodule.orthogonal_le fun z hz ↦ mem_unitaryInvariantSubspace_iff.mpr fun h ↦ ?_
    have h0 : ⟪U (Multiplicative.ofAdd h) z - z, z⟫_ℂ = 0 :=
      hz _ (Submodule.subset_span ⟨h, z, rfl⟩)
    rw [inner_sub_left, sub_eq_zero] at h0
    have hsq : ‖U (Multiplicative.ofAdd h) z - z‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), (U (Multiplicative.ofAdd h)).norm_map z, h0,
        inner_self_eq_norm_sq (𝕜 := ℂ)]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hD_zero : ∀ w ∈ D, Tendsto (fun n ↦ A n w) atTop (𝓝 0) := fun w hw ↦
    Submodule.span_induction (p := fun w _ ↦ Tendsto (fun n ↦ A n w) atTop (𝓝 0))
      (by rintro _ ⟨h, y, rfl⟩
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
            (by simpa using ((isFolnerSeq_iff_finset_symmDiff.mp hF).2 h).mul_const ‖y‖)
          have heq : A n (U (Multiplicative.ofAdd h) y - y) = (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n,
              (U (Multiplicative.ofAdd (g + h)) y - U (Multiplicative.ofAdd g) y) := by
            simp only [A, map_sub]; congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [ofAdd_add, map_mul]; rfl
          rw [heq]; exact norm_folnerAverage_shift_sub_le hF
            (fun g ↦ ((U (Multiplicative.ofAdd g)).norm_map y).le) h n)
      (by simp [A]) (fun _ _ _ _ hu hv ↦ by simpa only [hA_add, add_zero] using hu.add hv)
      (fun c _ _ hu ↦ by simpa only [hA_smul, smul_zero] using hu.const_smul c) hw
  have hcl_zero : ∀ w ∈ D.topologicalClosure, Tendsto (fun n ↦ A n w) atTop (𝓝 0) := fun w hw ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨w₀, hw₀D, hw₀_dist⟩ := Metric.mem_closure_iff.mp hw (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mp
      (hD_zero w₀ hw₀D))) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have h1 := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    calc ‖A n w‖ = ‖A n (w - w₀) + A n w₀‖ := by rw [← hA_add, sub_add_cancel]
      _ ≤ ‖w - w₀‖ + ‖A n w₀‖ := (norm_add_le _ _).trans (add_le_add (hA_norm n _) le_rfl)
      _ < ε / 2 + ε / 2 := add_lt_add (by rwa [← dist_eq_norm]) h1
      _ = ε := add_halves ε
  let p : ℋ := unitaryInvariantProjection U x
  have hp_tend : Tendsto (fun n ↦ A n p) atTop (𝓝 p) := tendsto_const_nhds.congr fun n ↦ by
    have hne : ((F n).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hF.card_pos n).ne'
    have hfix : ∀ g ∈ F n, U (Multiplicative.ofAdd g) p = p :=
      fun g _ ↦ (mem_unitaryInvariantSubspace_iff.mp (unitaryInvariantProjection_mem U x)) g
    simp only [A, Finset.sum_congr rfl hfix, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
      inv_smul_smul₀ hne]
  have hsub_mem : x - p ∈ Iᗮ := by
    simpa only [p, unitaryInvariantProjection_def] using
      Submodule.sub_starProjection_mem_orthogonal (K := I) x
  simpa only [add_zero] using (hp_tend.add (hcl_zero _ (hI_orth_le hsub_mem))).congr
    fun n ↦ by rw [← hA_add, add_sub_cancel]

/-- **Mean Ergodic Theorem for measure-preserving actions** (Corollary 3.3): along any Følner
sequence `F` in `G`, the Koopman Følner averages of `f : Lp ℂ 2 μ` converge in `Lp ℂ 2 μ` to
`actionInvariantProjection G X μ f`. -/
theorem tendsto_folnerAverage_actionInvariantProjection {G X : Type*} [AddCommGroup G]
    [MeasurableSpace X] (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] {F : ℕ → Finset G} (hF : IsFolnerSeq F) (f : Lp ℂ 2 μ) :
    Tendsto (fun n ↦ (((F n).card : ℂ)⁻¹) • ∑ g ∈ F n,
        koopmanUnitary G X μ (Multiplicative.ofAdd g) f)
      atTop (𝓝 (actionInvariantProjection G X μ f)) :=
  actionInvariantProjection_def G X μ ▸
    tendsto_folnerAverage_unitaryInvariantProjection (koopmanUnitary G X μ) hF f

end MeanErgodicTheorem

/-! ### 2. Eigenfunctions, Almost-Periodic and Weak-Mixing Subspaces -/

/-- An element `f : Lp ℂ 2 μ` is an eigenfunction of a measure-preserving `G`-action with character
`χ : Multiplicative G →* Circle` when `koopmanUnitary G X μ (ofAdd g) f = χ(g) • f` for every
`g : G`. -/
def IsActionEigenfunction (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    (χ : Multiplicative G →* Circle) (f : Lp ℂ 2 μ) : Prop :=
  ∀ g : G, koopmanUnitary G X μ (Multiplicative.ofAdd g) f = (χ (Multiplicative.ofAdd g) : ℂ) • f

/-- Definitional unfolding of `IsActionEigenfunction`. -/
theorem isActionEigenfunction_def (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    (χ : Multiplicative G →* Circle) (f : Lp ℂ 2 μ) :
    IsActionEigenfunction G X μ χ f =
      (∀ g : G, koopmanUnitary G X μ (Multiplicative.ofAdd g) f =
        (χ (Multiplicative.ofAdd g) : ℂ) • f) := by rfl

@[simp, grind =]
theorem isActionEigenfunction_iff {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    {μ : Measure X} [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    {χ : Multiplicative G →* Circle} {f : Lp ℂ 2 μ} :
    IsActionEigenfunction G X μ χ f ↔
      ∀ g : G, koopmanUnitary G X μ (Multiplicative.ofAdd g) f =
        (χ (Multiplicative.ofAdd g) : ℂ) • f := by rfl

/-- The closed almost-periodic subspace `𝒜𝒫 ⊆ Lp ℂ 2 μ`, defined as the closure of the `ℂ`-linear
span of all eigenfunctions of the `G`-action on `(X, μ)`. -/
noncomputable def almostPeriodicSubspace (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] :
    Submodule ℂ (Lp ℂ 2 μ) :=
  (Submodule.span ℂ
    {f : Lp ℂ 2 μ | ∃ χ : Multiplicative G →* Circle, IsActionEigenfunction G X μ χ f}
    ).topologicalClosure

/-- Definitional unfolding of `almostPeriodicSubspace`. -/
theorem almostPeriodicSubspace_def (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] :
    almostPeriodicSubspace G X μ =
      (Submodule.span ℂ
        {f : Lp ℂ 2 μ | ∃ χ : Multiplicative G →* Circle, IsActionEigenfunction G X μ χ f}
        ).topologicalClosure := by rfl

section AlmostPeriodicProjectionDefs

variable {G X : Type*} [AddCommGroup G] [MeasurableSpace X]

/-- `almostPeriodicSubspace G X μ` is norm-closed in `Lp ℂ 2 μ`. -/
theorem isClosed_almostPeriodicSubspace (μ : Measure X) [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] :
    IsClosed (almostPeriodicSubspace G X μ : Set (Lp ℂ 2 μ)) := by
  rw [almostPeriodicSubspace_def]; exact Submodule.isClosed_topologicalClosure _

/-- `almostPeriodicSubspace G X μ` admits an orthogonal projection in `Lp ℂ 2 μ`. -/
instance instHasOrthogonalProjectionAlmostPeriodicSubspace (μ : Measure X) [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] :
    (almostPeriodicSubspace G X μ).HasOrthogonalProjection := by
  have : CompleteSpace (almostPeriodicSubspace G X μ) :=
    (isClosed_almostPeriodicSubspace (G := G) μ).completeSpace_coe
  infer_instance

/-- Every action eigenfunction lies in `almostPeriodicSubspace G X μ`. -/
theorem mem_almostPeriodicSubspace_of_isActionEigenfunction {μ : Measure X} [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] {χ : Multiplicative G →* Circle}
    {f : Lp ℂ 2 μ} (hf : IsActionEigenfunction G X μ χ f) :
    f ∈ almostPeriodicSubspace G X μ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨χ, hf⟩)

end AlmostPeriodicProjectionDefs

/-- Orthogonal projection `P_𝒜𝒫 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ` onto `almostPeriodicSubspace G X μ`. -/
noncomputable def almostPeriodicProjection (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (almostPeriodicSubspace G X μ).starProjection

/-- Definitional unfolding of `almostPeriodicProjection`. -/
theorem almostPeriodicProjection_def (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] :
    almostPeriodicProjection G X μ = (almostPeriodicSubspace G X μ).starProjection := by rfl

/-- The weak-mixing subspace `𝒲ℳ := 𝒜𝒫ᗮ ⊆ Lp ℂ 2 μ`, defined as the orthogonal complement of
`almostPeriodicSubspace G X μ`. -/
noncomputable def weakMixingSubspace (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] :
    Submodule ℂ (Lp ℂ 2 μ) :=
  (almostPeriodicSubspace G X μ)ᗮ

/-- Definitional unfolding of `weakMixingSubspace`. -/
theorem weakMixingSubspace_def (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] :
    weakMixingSubspace G X μ = (almostPeriodicSubspace G X μ)ᗮ := by rfl

section EigenfunctionsAndSubspaces

variable {G X : Type*} [AddCommGroup G] [MeasurableSpace X]

/-- `almostPeriodicProjection G X μ f` lies in `almostPeriodicSubspace G X μ`. -/
theorem almostPeriodicProjection_mem (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] (f : Lp ℂ 2 μ) :
    almostPeriodicProjection G X μ f ∈ almostPeriodicSubspace G X μ := by
  rw [almostPeriodicProjection_def]; exact Submodule.starProjection_apply_mem _ f

@[simp]
theorem almostPeriodicProjection_eq_self_iff (μ : Measure X) [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] {f : Lp ℂ 2 μ} :
    almostPeriodicProjection G X μ f = f ↔ f ∈ almostPeriodicSubspace G X μ := by
  rw [almostPeriodicProjection_def]; exact Submodule.starProjection_eq_self_iff

@[simp, grind =]
theorem mem_weakMixingSubspace_iff {μ : Measure X} [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] {f : Lp ℂ 2 μ} :
    f ∈ weakMixingSubspace G X μ ↔ f ∈ (almostPeriodicSubspace G X μ)ᗮ := by rfl

/-- `weakMixingSubspace G X μ` is norm-closed in `Lp ℂ 2 μ`. -/
theorem isClosed_weakMixingSubspace (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] :
    IsClosed (weakMixingSubspace G X μ : Set (Lp ℂ 2 μ)) := by
  rw [weakMixingSubspace_def]; exact Submodule.isClosed_orthogonal _

/-- Membership in `weakMixingSubspace G X μ` is equivalent to orthogonality to every action
eigenfunction. -/
theorem mem_weakMixingSubspace_iff_forall_inner_eq_zero {μ : Measure X} [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] {f : Lp ℂ 2 μ} :
    f ∈ weakMixingSubspace G X μ ↔
      ∀ (χ : Multiplicative G →* Circle) (φ : Lp ℂ 2 μ),
        IsActionEigenfunction G X μ χ φ → ⟪φ, f⟫_ℂ = 0 := by
  rw [weakMixingSubspace_def, almostPeriodicSubspace_def, Submodule.orthogonal_closure,
    Submodule.mem_orthogonal]
  refine ⟨fun hf χ φ hφ ↦ hf φ (Submodule.subset_span ⟨χ, hφ⟩), fun hf u hu ↦
    Submodule.span_induction (p := fun u _ ↦ ⟪u, f⟫_ℂ = 0)
      (fun φ (hφ : ∃ χ, IsActionEigenfunction G X μ χ φ) ↦ let ⟨χ, h⟩ := hφ; hf χ φ h)
      (inner_zero_left f) (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu⟩

@[simp]
theorem almostPeriodicProjection_eq_zero_iff (μ : Measure X) [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] {f : Lp ℂ 2 μ} :
    almostPeriodicProjection G X μ f = 0 ↔ f ∈ weakMixingSubspace G X μ := by
  rw [almostPeriodicProjection_def, weakMixingSubspace_def,
    ← Submodule.ker_starProjection (almostPeriodicSubspace G X μ)]
  rfl

/-- The residual `f - almostPeriodicProjection G X μ f` lies in `weakMixingSubspace G X μ`. -/
theorem sub_almostPeriodicProjection_mem_weakMixingSubspace (μ : Measure X) [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] (f : Lp ℂ 2 μ) :
    f - almostPeriodicProjection G X μ f ∈ weakMixingSubspace G X μ := by
  rw [almostPeriodicProjection_def, weakMixingSubspace_def]
  exact Submodule.sub_starProjection_mem_orthogonal f

/-- Additivity of the Koopman unitary representation on `G`. -/
theorem koopmanUnitary_add {μ : Measure X} [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] (g₁ g₂ : G) (f : Lp ℂ 2 μ) :
    koopmanUnitary G X μ (Multiplicative.ofAdd (g₁ + g₂)) f =
      koopmanUnitary G X μ (Multiplicative.ofAdd g₁)
        (koopmanUnitary G X μ (Multiplicative.ofAdd g₂) f) := by
  have hm := congrArg (fun T : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ ↦ T f)
    (map_mul (koopmanUnitary G X μ) (Multiplicative.ofAdd g₁) (Multiplicative.ofAdd g₂))
  rwa [← ofAdd_add] at hm

/-- Cancellation of `T_{-g} (T_g f) = f` for the Koopman unitary representation. -/
theorem koopmanUnitary_neg_cancel {μ : Measure X} [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] (g : G) (f : Lp ℂ 2 μ) :
    koopmanUnitary G X μ (Multiplicative.ofAdd (-g))
      (koopmanUnitary G X μ (Multiplicative.ofAdd g) f) = f := by
  rw [← koopmanUnitary_add, neg_add_cancel, ofAdd_zero, map_one]; rfl

/-- Any bounded linear operator mapping every action eigenfunction into `almostPeriodicSubspace`
preserves `almostPeriodicSubspace`. -/
theorem almostPeriodicSubspace_le_of_eigenfunction {μ : Measure X} [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] (L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (heig : ∀ {χ : Multiplicative G →* Circle} {u : Lp ℂ 2 μ},
      IsActionEigenfunction G X μ χ u → L u ∈ almostPeriodicSubspace G X μ) :
    almostPeriodicSubspace G X μ ≤ (almostPeriodicSubspace G X μ).comap L.toLinearMap := by
  rw [almostPeriodicSubspace_def]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    ((isClosed_almostPeriodicSubspace (G := G) μ).preimage L.continuous)
  rintro u ⟨χ, h⟩; exact heig h

/-- `almostPeriodicSubspace G X μ` is invariant under the Koopman action `koopmanUnitary`. -/
theorem koopmanUnitary_mem_almostPeriodicSubspace {μ : Measure X} [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] (g : G) {f : Lp ℂ 2 μ}
    (hf : f ∈ almostPeriodicSubspace G X μ) :
    koopmanUnitary G X μ (Multiplicative.ofAdd g) f ∈ almostPeriodicSubspace G X μ :=
  almostPeriodicSubspace_le_of_eigenfunction
    (koopmanUnitary G X μ (Multiplicative.ofAdd g)).toLinearIsometry.toContinuousLinearMap
    (fun {χ _} h ↦ by
      change koopmanUnitary G X μ (Multiplicative.ofAdd g) _ ∈ _
      rw [h g]; exact (almostPeriodicSubspace G X μ).smul_mem _
        (mem_almostPeriodicSubspace_of_isActionEigenfunction h)) hf

/-- `weakMixingSubspace G X μ` is invariant under the Koopman action `koopmanUnitary`. -/
theorem koopmanUnitary_mem_weakMixingSubspace {μ : Measure X} [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] (g : G) {f : Lp ℂ 2 μ}
    (hf : f ∈ weakMixingSubspace G X μ) :
    koopmanUnitary G X μ (Multiplicative.ofAdd g) f ∈ weakMixingSubspace G X μ := by
  rw [mem_weakMixingSubspace_iff, Submodule.mem_orthogonal] at hf ⊢
  intro u hu
  have hiso := (koopmanUnitary G X μ (Multiplicative.ofAdd (-g))).inner_map_map u
    (koopmanUnitary G X μ (Multiplicative.ofAdd g) f)
  rw [koopmanUnitary_neg_cancel] at hiso
  rw [← hiso, hf _ (koopmanUnitary_mem_almostPeriodicSubspace (-g) hu)]

/-- `koopmanUnitary` commutes with `almostPeriodicProjection`. -/
theorem koopmanUnitary_almostPeriodicProjection_comm (μ : Measure X) [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] (g : G) (f : Lp ℂ 2 μ) :
    koopmanUnitary G X μ (Multiplicative.ofAdd g) (almostPeriodicProjection G X μ f) =
      almostPeriodicProjection G X μ (koopmanUnitary G X μ (Multiplicative.ofAdd g) f) := by
  rw [almostPeriodicProjection_def]
  refine (Submodule.eq_starProjection_of_mem_orthogonal
    (koopmanUnitary_mem_almostPeriodicSubspace g (almostPeriodicProjection_mem μ f)) ?_).symm
  rw [← map_sub]
  exact koopmanUnitary_mem_weakMixingSubspace g
    (sub_almostPeriodicProjection_mem_weakMixingSubspace μ f)

/-- `koopmanUnitary` commutes with pointwise complex conjugation `star` on `Lp ℂ 2 μ`. -/
theorem koopmanUnitary_star {μ : Measure X} [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] (g : G) (f : Lp ℂ 2 μ) :
    koopmanUnitary G X μ (Multiplicative.ofAdd g) (star f) =
      star (koopmanUnitary G X μ (Multiplicative.ofAdd g) f) := by
  apply Lp.ext
  filter_upwards [(koopmanUnitary_apply_coeFn μ g (star f)).trans
      ((measurePreserving_vadd g μ).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star f)),
    (Lp.coeFn_star (koopmanUnitary G X μ (Multiplicative.ofAdd g) f)).trans
      ((koopmanUnitary_apply_coeFn μ g f).mono fun _ hx ↦ congrArg star hx)] with x hx1 hx2
  rw [hx1, hx2]; rfl

/-- Complex conjugation on `Lp ℂ 2 μ` conjugates inner products. -/
theorem inner_star_star_lp {μ : Measure X} (u v : Lp ℂ 2 μ) :
    ⟪star u, star v⟫_ℂ = conj ⟪u, v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star u, Lp.coeFn_star v] with x hu hv
  rw [hu, hv, Pi.star_apply, Pi.star_apply]
  simp [RCLike.inner_apply, map_mul]

/-- Complex conjugation maps an eigenfunction for character `χ` to an eigenfunction for `χ⁻¹`. -/
theorem IsActionEigenfunction.star_mem {μ : Measure X} [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] {χ : Multiplicative G →* Circle} {f : Lp ℂ 2 μ}
    (hf : IsActionEigenfunction G X μ χ f) :
    IsActionEigenfunction G X μ χ⁻¹ (star f) := fun g ↦ by
  rw [koopmanUnitary_star, hf g, star_smul, MonoidHom.inv_apply, Circle.coe_inv_eq_conj,
    RCLike.star_def]

/-- `almostPeriodicSubspace G X μ` is closed under pointwise complex conjugation `star`. -/
theorem star_mem_almostPeriodicSubspace {μ : Measure X} [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] {f : Lp ℂ 2 μ} (hf : f ∈ almostPeriodicSubspace G X μ) :
    star f ∈ almostPeriodicSubspace G X μ := by
  have hspan : ∀ w ∈ Submodule.span ℂ
      {u : Lp ℂ 2 μ | ∃ χ : Multiplicative G →* Circle, IsActionEigenfunction G X μ χ u},
      star w ∈ almostPeriodicSubspace G X μ := fun w hw ↦ by
    refine Submodule.span_induction (p := fun w _ ↦ star w ∈ almostPeriodicSubspace G X μ)
      ?_ (by rw [star_zero]; exact (almostPeriodicSubspace G X μ).zero_mem)
      (fun _ _ _ _ hx hy ↦ by rw [star_add]; exact (almostPeriodicSubspace G X μ).add_mem hx hy)
      (fun _ _ _ hx ↦ by rw [star_smul]; exact (almostPeriodicSubspace G X μ).smul_mem _ hx) hw
    rintro u ⟨χ, h⟩
    exact mem_almostPeriodicSubspace_of_isActionEigenfunction (IsActionEigenfunction.star_mem h)
  exact closure_minimal (fun w hw ↦ hspan w hw)
    ((isClosed_almostPeriodicSubspace (G := G) μ).preimage continuous_star) hf

/-- `weakMixingSubspace G X μ` is closed under pointwise complex conjugation `star`. -/
theorem star_mem_weakMixingSubspace {μ : Measure X} [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] {f : Lp ℂ 2 μ} (hf : f ∈ weakMixingSubspace G X μ) :
    star f ∈ weakMixingSubspace G X μ := by
  rw [mem_weakMixingSubspace_iff, Submodule.mem_orthogonal] at hf ⊢
  intro u hu
  have hstar : ⟪u, star f⟫_ℂ = conj ⟪star u, f⟫_ℂ := by
    simpa [star_star] using inner_star_star_lp (star u) f
  rw [hstar, hf (star u) (star_mem_almostPeriodicSubspace hu), map_zero]

/-- Every `G`-invariant `L²` function is an eigenfunction for the trivial character `1`, so
`actionInvariantSubspace G X μ ≤ almostPeriodicSubspace G X μ`. -/
theorem actionInvariantSubspace_le_almostPeriodicSubspace (μ : Measure X) [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] :
    actionInvariantSubspace G X μ ≤ almostPeriodicSubspace G X μ := fun _ hf ↦
  mem_almostPeriodicSubspace_of_isActionEigenfunction (χ := 1) fun g ↦ by
    simpa using (mem_actionInvariantSubspace_iff.mp hf) g

/-- On a finite measure space, the constant indicator `1_univ` belongs to
`almostPeriodicSubspace G X μ`. -/
theorem indicatorLpTwo_univ_mem_almostPeriodicSubspace (μ : Measure X) [IsFiniteMeasure μ]
    [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] :
    indicatorLpTwo μ Set.univ MeasurableSet.univ ∈ almostPeriodicSubspace G X μ := by
  refine actionInvariantSubspace_le_almostPeriodicSubspace μ
    (mem_actionInvariantSubspace_iff.mpr fun g ↦ Lp.ext ?_)
  filter_upwards [koopmanUnitary_apply_coeFn μ g (indicatorLpTwo μ Set.univ MeasurableSet.univ),
    (measurePreserving_vadd g μ).quasiMeasurePreserving.ae_eq_comp
      (indicatorLpTwo_coeFn μ Set.univ MeasurableSet.univ),
    indicatorLpTwo_coeFn μ Set.univ MeasurableSet.univ] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx2; rw [hx1, hx2, hx3]; simp

/-- On a finite measure space, every constant function `Lp.const 2 μ c` belongs to
`almostPeriodicSubspace G X μ`. -/
theorem const_mem_almostPeriodicSubspace (μ : Measure X) [IsFiniteMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] (c : ℂ) :
    Lp.const 2 μ c ∈ almostPeriodicSubspace G X μ := by
  have heq : Lp.const 2 μ c = c • indicatorLpTwo μ Set.univ MeasurableSet.univ := Lp.ext <| by
    filter_upwards [Lp.coeFn_const 2 μ c,
      Lp.coeFn_smul c (indicatorLpTwo μ Set.univ MeasurableSet.univ),
      indicatorLpTwo_coeFn μ Set.univ MeasurableSet.univ] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]; simp
  rw [heq]
  exact (almostPeriodicSubspace G X μ).smul_mem c
    (indicatorLpTwo_univ_mem_almostPeriodicSubspace (G := G) μ)

private lemma memLp_truncate_aux {μ : Measure X} (f : Lp ℂ 2 μ) (M : ℝ) (hM : 0 ≤ M) :
    let fn : X → ℂ := fun x ↦ if ‖(f : X → ℂ) x‖ ≤ M then (f : X → ℂ) x else 0
    MemLp fn ⊤ μ ∧ MemLp fn 2 μ := by
  intro fn
  let f₀ : X → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hf₀_meas : StronglyMeasurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hf₀_ae : (f : X → ℂ) =ᵐ[μ] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  let s : Set X := {x | ‖f₀ x‖ ≤ M}
  have hae : fn =ᵐ[μ] s.indicator f₀ := hf₀_ae.mono fun x hx ↦ by
    dsimp only [fn, s]; rw [hx]; by_cases h : ‖f₀ x‖ ≤ M <;> simp [h]
  have hs_meas : MeasurableSet s := measurableSet_Iic.preimage hf₀_meas.norm.measurable
  have hmeas : AEStronglyMeasurable fn μ :=
    (hf₀_meas.indicator hs_meas).aestronglyMeasurable.congr hae.symm
  refine ⟨memLp_top_of_bound hmeas M (Eventually.of_forall fun x ↦ ?_),
    (Lp.memLp f).mono hmeas (Eventually.of_forall fun x ↦ ?_)⟩
  · dsimp only [fn]; by_cases hx : ‖(f : X → ℂ) x‖ ≤ M <;> simp [hx, hM]
  · dsimp only [fn]; by_cases hx : ‖(f : X → ℂ) x‖ ≤ M <;> simp [hx]

/-- Truncating an eigenfunction `f` by `‖f x‖ ≤ M` produces a bounded (`L^∞`) eigenfunction with
the same character `χ`. -/
theorem exists_truncate_isActionEigenfunction {μ : Measure X} [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] {χ : Multiplicative G →* Circle}
    {f : Lp ℂ 2 μ} (hf : IsActionEigenfunction G X μ χ f) (M : ℝ) (hM : 0 ≤ M) :
    ∃ fM : Lp ℂ 2 μ, MemLp (fM : X → ℂ) ⊤ μ ∧ IsActionEigenfunction G X μ χ fM ∧
      (fM : X → ℂ) =ᵐ[μ] fun x ↦ if ‖(f : X → ℂ) x‖ ≤ M then (f : X → ℂ) x else 0 := by
  let fn : X → ℂ := fun x ↦ if ‖(f : X → ℂ) x‖ ≤ M then (f : X → ℂ) x else 0
  have ⟨htop, htwo⟩ := memLp_truncate_aux f M hM
  let fM : Lp ℂ 2 μ := htwo.toLp fn
  refine ⟨fM, htop.ae_eq htwo.coeFn_toLp.symm, fun g ↦ Lp.ext ?_, htwo.coeFn_toLp⟩
  let cg : ℂ := (χ (Multiplicative.ofAdd g) : ℂ)
  have hfg : (fun x ↦ (f : X → ℂ) (g +ᵥ x)) =ᵐ[μ] fun x ↦ cg * (f : X → ℂ) x :=
    (koopmanUnitary_apply_coeFn μ g f).symm.trans ((hf g) ▸ Lp.coeFn_smul cg f)
  filter_upwards [koopmanUnitary_apply_coeFn μ g fM,
    (measurePreserving_vadd g μ).quasiMeasurePreserving.ae_eq_comp htwo.coeFn_toLp,
    Lp.coeFn_smul cg fM, htwo.coeFn_toLp, hfg] with x h1 h2 h3 h4 hxg
  have h2' : (fM : X → ℂ) (g +ᵥ x) = fn (g +ᵥ x) := h2
  have hxg' : (f : X → ℂ) (g +ᵥ x) = cg * (f : X → ℂ) x := hxg
  have hnorm : ‖(f : X → ℂ) (g +ᵥ x)‖ = ‖(f : X → ℂ) x‖ := by
    rw [hxg', norm_mul, Circle.norm_coe, one_mul]
  change (koopmanUnitary G X μ (Multiplicative.ofAdd g) fM : X → ℂ) x =
    ((cg • fM : Lp ℂ 2 μ) : X → ℂ) x
  rw [h1, h3, Pi.smul_apply, smul_eq_mul, h4, h2']; dsimp only [fn]; rw [hnorm, hxg']
  split_ifs <;> simp

/-- The `ℂ`-linear span of essentially bounded (`L^∞`) action eigenfunctions is dense in
`almostPeriodicSubspace G X μ`. -/
theorem span_bounded_eigenfunctions_closure_eq_almostPeriodicSubspace (μ : Measure X)
    [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] :
    (Submodule.span ℂ
      {f : Lp ℂ 2 μ | MemLp (f : X → ℂ) ⊤ μ ∧
        ∃ χ : Multiplicative G →* Circle, IsActionEigenfunction G X μ χ f}).topologicalClosure =
      almostPeriodicSubspace G X μ := by
  refine le_antisymm (Submodule.topologicalClosure_mono (Submodule.span_mono fun _ h ↦ h.2)) ?_
  rw [almostPeriodicSubspace_def]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (Submodule.isClosed_topologicalClosure _)
  rintro f ⟨χ, hf⟩
  choose fN hfN_top hfN_eig hfN_ae using fun n : ℕ ↦
    exists_truncate_isActionEigenfunction hf (n : ℝ) (Nat.cast_nonneg n)
  have htend : Tendsto fN atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let fn : ℕ → X → ℂ := fun n x ↦ if ‖(f : X → ℂ) x‖ ≤ (n : ℝ) then (f : X → ℂ) x else 0
    have hF_meas (n : ℕ) : AEStronglyMeasurable (fun x ↦ fn n x - (f : X → ℂ) x) μ :=
      (memLp_truncate_aux f (n : ℝ) (Nat.cast_nonneg n)).2.aestronglyMeasurable.sub
        (Lp.aestronglyMeasurable f)
    have hlint : Tendsto (fun n : ℕ ↦ ∫⁻ x, ‖fn n x - (f : X → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ)
        atTop (𝓝 0) := by
      have hdom : Tendsto (fun n : ℕ ↦ ∫⁻ x, ‖fn n x - (f : X → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ)
          atTop (𝓝 (∫⁻ _ : X, (0 : ℝ≥0∞) ∂μ)) :=
        tendsto_lintegral_of_dominated_convergence'
          (fun x ↦ ‖(f : X → ℂ) x‖ₑ ^ (2 : ℝ)) (fun n ↦ (hF_meas n).eNorm.pow_const _)
          (fun n ↦ Eventually.of_forall fun x ↦ ENNReal.rpow_le_rpow
            (by dsimp only [fn]; split_ifs <;> simp) (by norm_num))
          (by simpa using (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
            (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
            (Lp.memLp f).eLpNorm_lt_top).ne)
          (Eventually.of_forall fun x ↦ by
            obtain ⟨N, hN⟩ := exists_nat_ge ‖(f : X → ℂ) x‖
            exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ by
              have hle : ‖(f : X → ℂ) x‖ ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
              simp [fn, hle]⟩))
      simpa using hdom
    have hlim : Tendsto (fun n : ℕ ↦ eLpNorm (fun x ↦ (fN n : X → ℂ) x - (f : X → ℂ) x) 2 μ)
        atTop (𝓝 0) := by
      have hrpow := ((ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).tendsto 0).comp hlint
      simp only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at hrpow
      refine hrpow.congr fun n ↦ ?_
      have hc : eLpNorm (fun x ↦ (fN n : X → ℂ) x - (f : X → ℂ) x) 2 μ =
          eLpNorm (fun x ↦ fn n x - (f : X → ℂ) x) 2 μ :=
        eLpNorm_congr_ae <| (hfN_ae n).mono fun x hx ↦ by dsimp only; rw [hx]
      rw [hc, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) (hF_meas n)]
      norm_num
    have htoReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
    simp only [Function.comp_def, ENNReal.toReal_zero] at htoReal
    exact htoReal.congr fun n ↦ by
      rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub (fN n) f)]; rfl
  exact mem_closure_of_tendsto htend
    (Eventually.of_forall fun n ↦ Submodule.subset_span ⟨hfN_top n, χ, hfN_eig n⟩)

/-- Pointwise product of an `L^∞` function and an `L²` function lies in `L²`. -/
theorem memLp_two_mul_top {μ : Measure X} {f g : X → ℂ}
    (hf : MemLp f ⊤ μ) (hg : MemLp g 2 μ) : MemLp (fun x ↦ f x * g x) 2 μ :=
  hf.mul hg

/-- Bounded multiplication operator `v ↦ u * v` on `Lp ℂ 2 μ` for an essentially bounded
`u : Lp ℂ 2 μ`. -/
noncomputable def mulLpTop {μ : Measure X} (u : Lp ℂ 2 μ)
    (hu : MemLp (u : X → ℂ) ⊤ μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (memLp_two_mul_top hu (Lp.memLp v)).toLp
        (fun x ↦ (u : X → ℂ) x * (v : X → ℂ) x)
      map_add' := fun v₁ v₂ ↦ Lp.ext <| by
        filter_upwards [(memLp_two_mul_top hu (Lp.memLp (v₁ + v₂))).coeFn_toLp,
          Lp.coeFn_add ((memLp_two_mul_top hu (Lp.memLp v₁)).toLp _)
            ((memLp_two_mul_top hu (Lp.memLp v₂)).toLp _),
          (memLp_two_mul_top hu (Lp.memLp v₁)).coeFn_toLp,
          (memLp_two_mul_top hu (Lp.memLp v₂)).coeFn_toLp,
          Lp.coeFn_add v₁ v₂] with x h1 h2 h3 h4 h5
        simp only [h1, h2, Pi.add_apply, h3, h4, h5, mul_add]
      map_smul' := fun c v ↦ Lp.ext <| by
        filter_upwards [(memLp_two_mul_top hu (Lp.memLp (c • v))).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_two_mul_top hu (Lp.memLp v)).toLp _),
          (memLp_two_mul_top hu (Lp.memLp v)).coeFn_toLp, Lp.coeFn_smul c v] with x h1 h2 h3 h4
        simp only [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, RingHom.id_apply]; ring }
    (eLpNorm (u : X → ℂ) ⊤ μ).toReal fun v ↦ by
      change ‖(memLp_two_mul_top hu (Lp.memLp v)).toLp _‖ ≤ _; rw [Lp.norm_toLp]
      have hle := eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := 2) (r := 2) (μ := μ)
        (Lp.aestronglyMeasurable u) (Lp.aestronglyMeasurable v)
      simpa [ENNReal.toReal_mul, Lp.norm_def] using (ENNReal.toReal_le_toReal
        (memLp_two_mul_top hu (Lp.memLp v)).eLpNorm_lt_top.ne
        (ENNReal.mul_ne_top hu.eLpNorm_lt_top.ne (Lp.memLp v).eLpNorm_lt_top.ne)).mpr hle

/-- Pointwise evaluation formula for `mulLpTop`. -/
theorem mulLpTop_apply {μ : Measure X} (u : Lp ℂ 2 μ) (hu : MemLp (u : X → ℂ) ⊤ μ)
    (v : Lp ℂ 2 μ) :
    mulLpTop u hu v =
      (memLp_two_mul_top hu (Lp.memLp v)).toLp (fun x ↦ (u : X → ℂ) x * (v : X → ℂ) x) := by
  rfl

/-- Almost-everywhere evaluation of `mulLpTop u hu v` as pointwise multiplication. -/
theorem mulLpTop_coeFn {μ : Measure X} (u : Lp ℂ 2 μ) (hu : MemLp (u : X → ℂ) ⊤ μ)
    (v : Lp ℂ 2 μ) :
    (mulLpTop u hu v : X → ℂ) =ᵐ[μ] fun x ↦ (u : X → ℂ) x * (v : X → ℂ) x := by
  rw [mulLpTop_apply]
  exact (memLp_two_mul_top hu (Lp.memLp v)).coeFn_toLp

/-- Operator norm bound `‖mulLpTop u hu‖ ≤ ‖u‖_{L^∞}`. -/
theorem norm_mulLpTop_le {μ : Measure X} (u : Lp ℂ 2 μ) (hu : MemLp (u : X → ℂ) ⊤ μ) :
    ‖mulLpTop u hu‖ ≤ (eLpNorm (u : X → ℂ) ⊤ μ).toReal := by
  dsimp only [mulLpTop]
  exact LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

/-- Pointwise multiplication by an essentially bounded element of `almostPeriodicSubspace` preserves
`almostPeriodicSubspace`. -/
theorem mul_mem_almostPeriodicSubspace_of_memLp_top {μ : Measure X} [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] {f g : Lp ℂ 2 μ}
    (hf_top : MemLp (f : X → ℂ) ⊤ μ) (hf_ap : f ∈ almostPeriodicSubspace G X μ)
    (hg_ap : g ∈ almostPeriodicSubspace G X μ)
    (hfg : MemLp (fun x ↦ (f : X → ℂ) x * (g : X → ℂ) x) 2 μ) :
    hfg.toLp (fun x ↦ (f : X → ℂ) x * (g : X → ℂ) x) ∈ almostPeriodicSubspace G X μ := by
  have heq : hfg.toLp (fun x ↦ (f : X → ℂ) x * (g : X → ℂ) x) = mulLpTop f hf_top g := rfl
  rw [heq]
  have heig_mul : ∀ (u v : Lp ℂ 2 μ) (hu : MemLp (u : X → ℂ) ⊤ μ)
      {χ₁ χ₂ : Multiplicative G →* Circle},
      IsActionEigenfunction G X μ χ₁ u → IsActionEigenfunction G X μ χ₂ v →
      IsActionEigenfunction G X μ (χ₁ * χ₂) (mulLpTop u hu v) := fun u v hu χ₁ χ₂ hu_e hv_e k ↦ by
    apply Lp.ext
    let c₁ : ℂ := (χ₁ (Multiplicative.ofAdd k) : ℂ)
    let c₂ : ℂ := (χ₂ (Multiplicative.ofAdd k) : ℂ)
    let c₁₂ : ℂ := ((χ₁ * χ₂) (Multiplicative.ofAdd k) : ℂ)
    have hc₁₂ : c₁₂ = c₁ * c₂ := by simp [c₁₂, c₁, c₂]
    have hu_k := (koopmanUnitary_apply_coeFn μ k u).symm.trans ((hu_e k) ▸ Lp.coeFn_smul c₁ u)
    have hv_k := (koopmanUnitary_apply_coeFn μ k v).symm.trans ((hv_e k) ▸ Lp.coeFn_smul c₂ v)
    filter_upwards [koopmanUnitary_apply_coeFn μ k (mulLpTop u hu v),
      (measurePreserving_vadd k μ).quasiMeasurePreserving.ae_eq_comp (mulLpTop_coeFn u hu v),
      Lp.coeFn_smul c₁₂ (mulLpTop u hu v), mulLpTop_coeFn u hu v,
      hu_k, hv_k] with x h1 h2 h3 h4 huk hvk
    dsimp only [Function.comp_apply] at h2
    have h2' : (mulLpTop u hu v : X → ℂ) (k +ᵥ x) =
        (u : X → ℂ) (k +ᵥ x) * (v : X → ℂ) (k +ᵥ x) := h2
    have h4' : (mulLpTop u hu v : X → ℂ) x = (u : X → ℂ) x * (v : X → ℂ) x := h4
    have huk' : (u : X → ℂ) (k +ᵥ x) = c₁ * (u : X → ℂ) x := huk
    have hvk' : (v : X → ℂ) (k +ᵥ x) = c₂ * (v : X → ℂ) x := hvk
    change (koopmanUnitary G X μ (Multiplicative.ofAdd k) (mulLpTop u hu v) : X → ℂ) x =
      ((c₁₂ • mulLpTop u hu v : Lp ℂ 2 μ) : X → ℂ) x
    rw [h1, h2', h3, Pi.smul_apply, smul_eq_mul, h4', huk', hvk', hc₁₂]; ring
  have hleft_eig : ∀ (u : Lp ℂ 2 μ) (hu : MemLp (u : X → ℂ) ⊤ μ)
      {χ : Multiplicative G →* Circle}, IsActionEigenfunction G X μ χ u →
      ∀ v ∈ almostPeriodicSubspace G X μ, mulLpTop u hu v ∈ almostPeriodicSubspace G X μ :=
    fun u hu _ hu_e _ hv ↦ almostPeriodicSubspace_le_of_eigenfunction (mulLpTop u hu)
      (fun h ↦ mem_almostPeriodicSubspace_of_isActionEigenfunction (heig_mul u _ hu hu_e h)) hv
  have hg_cl : g ∈ (Submodule.span ℂ
      {u : Lp ℂ 2 μ | MemLp (u : X → ℂ) ⊤ μ ∧
        ∃ χ : Multiplicative G →* Circle, IsActionEigenfunction G X μ χ u}).topologicalClosure :=
    (span_bounded_eigenfunctions_closure_eq_almostPeriodicSubspace (G := G) μ).symm ▸ hg_ap
  have hS_right : ∀ v ∈ Submodule.span ℂ
      {u : Lp ℂ 2 μ | MemLp (u : X → ℂ) ⊤ μ ∧
        ∃ χ : Multiplicative G →* Circle, IsActionEigenfunction G X μ χ u},
      mulLpTop f hf_top v ∈ almostPeriodicSubspace G X μ := fun v hv ↦ by
    refine Submodule.span_induction
      (p := fun v _ ↦ mulLpTop f hf_top v ∈ almostPeriodicSubspace G X μ)
      ?_ (by rw [map_zero]; exact (almostPeriodicSubspace G X μ).zero_mem)
      (fun _ _ _ _ hv₁ hv₂ ↦ by rw [map_add]; exact (almostPeriodicSubspace G X μ).add_mem hv₁ hv₂)
      (fun c _ _ hv' ↦ by rw [map_smul]; exact (almostPeriodicSubspace G X μ).smul_mem c hv') hv
    rintro u ⟨hu_top, _, hu_e⟩
    have hcomm : mulLpTop f hf_top u = mulLpTop u hu_top f := Lp.ext <| by
      filter_upwards [mulLpTop_coeFn f hf_top u, mulLpTop_coeFn u hu_top f] with x h1 h2
      rw [h1, h2, mul_comm]
    rw [hcomm]; exact hleft_eig u hu_top hu_e f hf_ap
  exact closure_minimal (fun v hv ↦ hS_right v hv)
    ((isClosed_almostPeriodicSubspace (G := G) μ).preimage (mulLpTop f hf_top).continuous) hg_cl

/-- Pointwise multiplication by an essentially bounded element of `almostPeriodicSubspace` preserves
`weakMixingSubspace`. -/
theorem mul_mem_weakMixingSubspace_of_mem_almostPeriodicSubspace {μ : Measure X} [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] {f g : Lp ℂ 2 μ}
    (hf_top : MemLp (f : X → ℂ) ⊤ μ) (hf_ap : f ∈ almostPeriodicSubspace G X μ)
    (hg_wm : g ∈ weakMixingSubspace G X μ)
    (hfg : MemLp (fun x ↦ (f : X → ℂ) x * (g : X → ℂ) x) 2 μ) :
    hfg.toLp (fun x ↦ (f : X → ℂ) x * (g : X → ℂ) x) ∈ weakMixingSubspace G X μ := by
  rw [mem_weakMixingSubspace_iff, Submodule.mem_orthogonal] at hg_wm ⊢
  intro u hu
  have hsf_top : MemLp ((star f : Lp ℂ 2 μ) : X → ℂ) ⊤ μ :=
    ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp' hf_top).ae_eq
      (Lp.coeFn_star f).symm
  have hsu_mem := memLp_two_mul_top hsf_top (Lp.memLp u)
  have hsu_ap := mul_mem_almostPeriodicSubspace_of_memLp_top hsf_top
    (star_mem_almostPeriodicSubspace hf_ap) hu hsu_mem
  have hinner :
      ⟪u, hfg.toLp (fun x ↦ (f : X → ℂ) x * (g : X → ℂ) x)⟫_ℂ =
      ⟪hsu_mem.toLp (fun x ↦ ((star f : Lp ℂ 2 μ) : X → ℂ) x * (u : X → ℂ) x), g⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hfg.coeFn_toLp, hsu_mem.coeFn_toLp, Lp.coeFn_star f] with x h1 h2 h3
    rw [h1, h2]; simp only [RCLike.inner_apply, map_mul, h3, Pi.star_apply, RCLike.star_def,
      Complex.conj_conj]; ring
  rw [hinner]; exact hg_wm _ hsu_ap

/-- Every finite-dimensional `G`-invariant subspace of `Lp ℂ 2 μ` is contained in
`almostPeriodicSubspace G X μ`. -/
theorem mem_almostPeriodicSubspace_of_finiteDimensional_invariant {μ : Measure X} [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    (W : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ W]
    (hW_inv : ∀ (g : G) (v : Lp ℂ 2 μ), v ∈ W →
      koopmanUnitary G X μ (Multiplicative.ofAdd g) v ∈ W) :
    W ≤ almostPeriodicSubspace G X μ := by
  suffices hmain : ∀ d : ℕ, ∀ (V : Submodule ℂ (Lp ℂ 2 μ)), [FiniteDimensional ℂ V] →
      Module.finrank ℂ V = d →
      (∀ (g : G) (v : Lp ℂ 2 μ), v ∈ V → koopmanUnitary G X μ (Multiplicative.ofAdd g) v ∈ V) →
      V ≤ almostPeriodicSubspace G X μ from hmain (Module.finrank ℂ W) W rfl hW_inv
  intro d; induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro V _ hdim hV_inv
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · rw [Submodule.finrank_eq_zero.mp hdim]; exact bot_le
    · let S : Set (Submodule ℂ (Lp ℂ 2 μ)) := {K | K ≤ V ∧ 0 < Module.finrank ℂ K ∧
        ∀ (g : G) (v : Lp ℂ 2 μ), v ∈ K → koopmanUnitary G X μ (Multiplicative.ofAdd g) v ∈ K}
      obtain ⟨K, ⟨hKV, hK_pos, hK_inv⟩, hK_min⟩ :=
        Nat.sInf_mem (s := {r | ∃ K ∈ S, Module.finrank ℂ K = r})
          ⟨d, V, ⟨le_rfl, hdim ▸ hd_pos, hV_inv⟩, hdim⟩
      have _ : FiniteDimensional ℂ K := FiniteDimensional.of_injective
        (Submodule.inclusion hKV) (Submodule.inclusion_injective hKV)
      have hK_eig : ∀ g : G, ∃ c : ℂ, ∀ v ∈ K,
          koopmanUnitary G X μ (Multiplicative.ofAdd g) v = c • v := fun g ↦ by
        have _ : Nontrivial K := Module.nontrivial_of_finrank_pos hK_pos
        let UgK : Module.End ℂ K := LinearMap.codRestrict K
          ((koopmanUnitary G X μ (Multiplicative.ofAdd g)).toLinearMap.comp K.subtype)
          (fun v ↦ hK_inv g v.1 v.2)
        obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue UgK
        refine ⟨c, ?_⟩
        let Eg : Submodule ℂ (Lp ℂ 2 μ) := Submodule.map K.subtype (Module.End.eigenspace UgK c)
        have hEg_le : Eg ≤ K := by rintro _ ⟨v, _, rfl⟩; exact v.2
        have hEg_pos : 0 < Module.finrank ℂ Eg := by
          obtain ⟨v, hv, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
          exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v.1, ⟨v, hv, rfl⟩⟩, fun h0 ↦
            hv_ne (Subtype.ext (congrArg (Subtype.val : Eg → Lp ℂ 2 μ) h0))⟩
        have hEg_inv : ∀ (h : G) (x : Lp ℂ 2 μ), x ∈ Eg →
            koopmanUnitary G X μ (Multiplicative.ofAdd h) x ∈ Eg := by
          rintro h _ ⟨v, hv, rfl⟩
          have hv_eq : koopmanUnitary G X μ (Multiplicative.ofAdd g) v.1 = c • v.1 :=
            congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv)
          refine ⟨⟨koopmanUnitary G X μ (Multiplicative.ofAdd h) v.1, hK_inv h v.1 v.2⟩,
            Module.End.mem_eigenspace_iff.mpr (Subtype.ext ?_), rfl⟩
          change koopmanUnitary G X μ (Multiplicative.ofAdd g)
            (koopmanUnitary G X μ (Multiplicative.ofAdd h) v.1) =
            c • koopmanUnitary G X μ (Multiplicative.ofAdd h) v.1
          rw [← koopmanUnitary_add, add_comm g h, koopmanUnitary_add, hv_eq, map_smul]
        have hEg_eq : Eg = K := Submodule.eq_of_le_of_finrank_eq hEg_le
          (le_antisymm (Submodule.finrank_mono hEg_le)
            (hK_min.symm ▸ Nat.sInf_le ⟨Eg, ⟨hEg_le.trans hKV, hEg_pos, hEg_inv⟩, rfl⟩))
        intro v hv; rcases hEg_eq.symm ▸ hv with ⟨w, hw, rfl⟩
        exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw)
      choose c hc using hK_eig
      obtain ⟨v₀, hv₀_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hK_pos
      have hv₀_val : (v₀ : Lp ℂ 2 μ) ≠ 0 := fun h0 ↦ hv₀_ne (Subtype.ext h0)
      have hc_norm (g : G) : ‖c g‖ = 1 := by
        have h1 := (koopmanUnitary G X μ (Multiplicative.ofAdd g)).norm_map v₀.1
        rw [hc g v₀.1 v₀.2, norm_smul] at h1
        exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv₀_val) (h1.trans (one_mul _).symm)
      let χ : Multiplicative G →* Circle :=
        { toFun := fun u ↦ ⟨c (Multiplicative.toAdd u), mem_sphere_zero_iff_norm.mpr (hc_norm _)⟩
          map_one' := Subtype.ext <| by
            have h0 := hc 0 v₀.1 v₀.2; rw [ofAdd_zero, map_one] at h0
            exact smul_left_injective ℂ hv₀_val (h0.symm.trans (one_smul ℂ v₀.1).symm)
          map_mul' := fun u₁ u₂ ↦ Subtype.ext <| by
            let g₁ := Multiplicative.toAdd u₁; let g₂ := Multiplicative.toAdd u₂
            apply smul_left_injective ℂ hv₀_val
            change c (g₁ + g₂) • v₀.1 = (c g₁ * c g₂) • v₀.1
            rw [← hc (g₁ + g₂) v₀.1 v₀.2, koopmanUnitary_add, hc g₂ v₀.1 v₀.2, map_smul,
              hc g₁ v₀.1 v₀.2, smul_smul, mul_comm] }
      have hK_le_ap : K ≤ almostPeriodicSubspace G X μ := fun v hv ↦
        mem_almostPeriodicSubspace_of_isActionEigenfunction (χ := χ) fun g ↦ hc g v hv
      let V' : Submodule ℂ (Lp ℂ 2 μ) := V ⊓ Kᗮ
      have hV'_le : V' ≤ V := inf_le_left
      have _ : FiniteDimensional ℂ V' := FiniteDimensional.of_injective
        (Submodule.inclusion hV'_le) (Submodule.inclusion_injective hV'_le)
      have hV'_inv : ∀ (g : G) (v : Lp ℂ 2 μ), v ∈ V' →
          koopmanUnitary G X μ (Multiplicative.ofAdd g) v ∈ V' := fun g v ⟨hvV, hvK⟩ ↦
        ⟨hV_inv g v hvV, fun u hu ↦ by
          have hiso := (koopmanUnitary G X μ (Multiplicative.ofAdd (-g))).inner_map_map u
            (koopmanUnitary G X μ (Multiplicative.ofAdd g) v)
          rw [koopmanUnitary_neg_cancel] at hiso; rw [← hiso, hvK _ (hK_inv (-g) u hu)]⟩
      have hdisj : K ⊓ V' = ⊥ := eq_bot_iff.mpr fun v ⟨hvK, _, hvKo⟩ ↦
        inner_self_eq_zero.mp (hvKo v hvK)
      have hdim_lt : Module.finrank ℂ V' < d := by
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq K V'
        rw [hdisj, finrank_bot ℂ (Lp ℂ 2 μ), add_zero] at hadd
        have hle : Module.finrank ℂ (K ⊔ V' : Submodule ℂ (Lp ℂ 2 μ)) ≤ Module.finrank ℂ V :=
          Submodule.finrank_mono (sup_le hKV hV'_le)
        omega
      have _ : CompleteSpace K := (Submodule.isClosed_of_finiteDimensional K).completeSpace_coe
      have hV_le_sup : V ≤ K ⊔ V' := fun v hv ↦ by
        rw [show v = K.starProjection v + (v - K.starProjection v) by abel]
        exact Submodule.add_mem_sup (Submodule.starProjection_apply_mem K v)
          ⟨V.sub_mem hv (hKV (Submodule.starProjection_apply_mem K v)),
            Submodule.sub_starProjection_mem_orthogonal v⟩
      exact hV_le_sup.trans (sup_le hK_le_ap (ih _ hdim_lt V' rfl hV'_inv))

end EigenfunctionsAndSubspaces

private noncomputable def smulLinearIsometryEquiv {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] (c : Circle) (U : ℋ ≃ₗᵢ[ℂ] ℋ) : ℋ ≃ₗᵢ[ℂ] ℋ where
  toFun x := (c : ℂ) • U x
  invFun x := ((c⁻¹ : Circle) : ℂ) • U.symm x
  map_add' x y := by rw [map_add, smul_add]
  map_smul' a x := by simp only [map_smul, RingHom.id_apply]; rw [smul_comm]
  left_inv x := by
    simp only [map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul,
      Circle.coe_inv_eq_conj, Complex.conj_mul', Circle.norm_coe, one_pow,
      Complex.ofReal_one, one_smul]
  right_inv x := by
    simp only [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul,
      Circle.coe_inv_eq_conj, Complex.mul_conj', Circle.norm_coe, one_pow,
      Complex.ofReal_one, one_smul]
  norm_map' x := by
    change ‖(c : ℂ) • U x‖ = ‖x‖
    rw [norm_smul, Circle.norm_coe, one_mul, U.norm_map]

/-- Twisted Koopman unitary representation `g ↦ (f ↦ χ(g) • T_{b • g} f)` on `Lp ℂ 2 μ`. -/
noncomputable def twistedKoopmanUnitary (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    (b : ℤ) (χ : Multiplicative G →* Circle) :
    Multiplicative G →* (Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) where
  toFun u := smulLinearIsometryEquiv (χ u)
    (koopmanUnitary G X μ (Multiplicative.ofAdd (b • Multiplicative.toAdd u)))
  map_one' := LinearIsometryEquiv.ext fun f ↦ by
    change (χ 1 : ℂ) • koopmanUnitary G X μ (Multiplicative.ofAdd (b • (0 : G))) f = f; simp
  map_mul' u₁ u₂ := LinearIsometryEquiv.ext fun f ↦ by
    let g₁ := Multiplicative.toAdd u₁; let g₂ := Multiplicative.toAdd u₂
    let c₁₂ : ℂ := (χ (u₁ * u₂) : ℂ); let c₁ : ℂ := (χ u₁ : ℂ); let c₂ : ℂ := (χ u₂ : ℂ)
    have hmul : c₁₂ = c₁ * c₂ := by simp [c₁₂, c₁, c₂]
    have hbg : b • Multiplicative.toAdd (u₁ * u₂) = b • g₁ + b • g₂ := by rw [toAdd_mul, smul_add]
    change c₁₂ •
        koopmanUnitary G X μ (Multiplicative.ofAdd (b • Multiplicative.toAdd (u₁ * u₂))) f =
      c₁ • koopmanUnitary G X μ (Multiplicative.ofAdd (b • g₁))
        (c₂ • koopmanUnitary G X μ (Multiplicative.ofAdd (b • g₂)) f)
    rw [hbg, koopmanUnitary_add, LinearIsometryEquiv.map_smul, smul_smul, hmul]

section TwistedKoopmanAPI

variable {G X : Type*} [AddCommGroup G] [MeasurableSpace X]

@[simp, grind =]
theorem twistedKoopmanUnitary_apply {μ : Measure X} [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] (b : ℤ) (χ : Multiplicative G →* Circle) (g : G) (f : Lp ℂ 2 μ) :
    twistedKoopmanUnitary G X μ b χ (Multiplicative.ofAdd g) f =
      (χ (Multiplicative.ofAdd g) : ℂ) •
        koopmanUnitary G X μ (Multiplicative.ofAdd (b • g)) f := by rfl

/-- When `b • G` has finite index in `G`, every vector invariant under the twisted Koopman action
`g ↦ χ(g) • T_{b • g}` lies in `almostPeriodicSubspace G X μ`. -/
theorem unitaryInvariantSubspace_twistedKoopmanUnitary_le_almostPeriodicSubspace {μ : Measure X}
    [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    (b : ℤ) (hb : (zsmulAddGroupHom b : G →+ G).range.FiniteIndex)
    (χ : Multiplicative G →* Circle) :
    unitaryInvariantSubspace (twistedKoopmanUnitary G X μ b χ) ≤
      almostPeriodicSubspace G X μ := by
  classical
  let H : AddSubgroup G := (zsmulAddGroupHom b : G →+ G).range
  have _ : H.FiniteIndex := hb
  have _ : Finite (G ⧸ H) := AddSubgroup.finite_quotient_of_finiteIndex
  intro v hv
  have hv_eq (k : G) : koopmanUnitary G X μ (Multiplicative.ofAdd (b • k)) v =
      (((χ (Multiplicative.ofAdd k))⁻¹ : Circle) : ℂ) • v := by
    have h1 := (mem_unitaryInvariantSubspace_iff.mp hv) k
    rw [twistedKoopmanUnitary_apply] at h1
    simpa only [smul_smul, Circle.coe_inv_eq_conj, Complex.conj_mul', Circle.norm_coe, one_pow,
      Complex.ofReal_one, one_smul] using
      congrArg (fun w : Lp ℂ 2 μ ↦ (((χ (Multiplicative.ofAdd k))⁻¹ : Circle) : ℂ) • w) h1
  let W : Submodule ℂ (Lp ℂ 2 μ) :=
    Submodule.span ℂ (Set.range fun g : G ↦ koopmanUnitary G X μ (Multiplicative.ofAdd g) v)
  let W₀ : Submodule ℂ (Lp ℂ 2 μ) := Submodule.span ℂ
    (Set.range fun q : G ⧸ H ↦ koopmanUnitary G X μ (Multiplicative.ofAdd (Quotient.out q)) v)
  have hW_le : W ≤ W₀ := Submodule.span_le.mpr <| by
    rintro _ ⟨g, rfl⟩; dsimp only
    let q : G ⧸ H := QuotientAddGroup.mk g; let r : G := Quotient.out q
    have hq : QuotientAddGroup.mk (s := H) r = QuotientAddGroup.mk (s := H) g := Quotient.out_eq q
    rw [QuotientAddGroup.eq] at hq
    obtain ⟨k, hk⟩ := (show -r + g = g - r by abel) ▸ hq
    have hg : g = r + b • k := by change b • k = g - r at hk; rw [hk]; abel
    rw [hg, koopmanUnitary_add, hv_eq k, map_smul]
    exact W₀.smul_mem _ (Submodule.subset_span ⟨q, rfl⟩)
  have _ : FiniteDimensional ℂ W₀ := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have _ : FiniteDimensional ℂ W := FiniteDimensional.of_injective
    (Submodule.inclusion hW_le) (Submodule.inclusion_injective hW_le)
  have hW_inv : ∀ (h : G) (w : Lp ℂ 2 μ), w ∈ W →
      koopmanUnitary G X μ (Multiplicative.ofAdd h) w ∈ W := fun h w hw ↦
    Submodule.span_induction
      (p := fun w _ ↦ koopmanUnitary G X μ (Multiplicative.ofAdd h) w ∈ W)
      (by rintro _ ⟨g, rfl⟩; dsimp only; rw [← koopmanUnitary_add]
          exact Submodule.subset_span ⟨h + g, rfl⟩)
      (by rw [map_zero]; exact W.zero_mem)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact W.add_mem hx hy)
      (fun a _ _ hx ↦ by rw [map_smul]; exact W.smul_mem a hx) hw
  have hv_W : v ∈ W := by
    have h0 : koopmanUnitary G X μ (Multiplicative.ofAdd (0 : G)) v = v := by simp
    rw [← h0]; exact Submodule.subset_span ⟨0, rfl⟩
  exact mem_almostPeriodicSubspace_of_finiteDimensional_invariant W hW_inv hv_W

end TwistedKoopmanAPI

end Papers.arxiv_2108_01302
