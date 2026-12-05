module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Petr N. Vabishchevich, "Some methods for solving equations
with an operator function and applications for problems with a fractional power
of an operator", arXiv:2105.10432 (2021-05-21), https://arxiv.org/abs/2105.10432.
Original paper copyright (c) 2021 Petr N. Vabishchevich, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Analysis.InnerProductSpace.RayleighTrace
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.FunctionalCalculusComparison
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Spectral Operator Calculus and Weighted Hilbert Norms for Operator-Function Approximation

Foundational definitions and spectral calculus lemmas on finite-dimensional real Hilbert spaces
for `arXiv:2105.10432`, Section 2.

## Main declarations

- `Papers.arxiv_2105_10432.weightedInner`, `Papers.arxiv_2105_10432.weightedNorm`:
  the $D$-weighted inner product $(u, v)_D = (D u, v)$ and energy norm
  $\|u\|_D = (D u, u)^{1/2}$ on a Hilbert space.
- `Papers.arxiv_2105_10432.minEigenvalue`, `Papers.arxiv_2105_10432.maxEigenvalue`:
  the extreme eigenvalues $\lambda_1 \le \dots \le \lambda_K$ of a self-adjoint operator in finite
  dimension, built on `LinearMap.IsSymmetric.eigenvaluesAsc`, together with Loewner and spectral
  bounds.
- Spectral functional calculus API for finite-dimensional self-adjoint operators `A : H →L[ℝ] H`:
  rank-one spectral decomposition `cfc_eq_sum_rankOne`, eigenbasis evaluation, spectral mapping
  `spectrum_cfc`, order bounds, Bochner/interval integral commutation
  `cfc_setIntegral_of_integrableOn` / `cfc_intervalIntegral_of_intervalIntegrable`,
  differentiation `hasDerivAt_cfc`, limits `tendsto_cfc`, exponentials, inverses, and fractional
  powers.

## Source correspondence

`apprOper.tex` (Section 2, `arXiv:2105.10432`):
- Weighted Hilbert space $H_D$: `Papers.arxiv_2105_10432.weightedInner`,
  `Papers.arxiv_2105_10432.weightedNorm`.
- Spectral setup `` and $\sigma(f(A)) = \{f(\lambda) : \lambda \in \sigma(A)\}$:
  `Papers.arxiv_2105_10432.minEigenvalue`, `Papers.arxiv_2105_10432.maxEigenvalue`,
  `Papers.arxiv_2105_10432.spectrum_cfc`.

## Formalization Notes

None in the foundational definitions (note: line 106 of the source prints `(u, v)_D^{1/2}`
for the weighted norm `(u, u)_D^{1/2}`).
-/

@[expose] public section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2105_10432

section WeightedNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The $D$-weighted inner product $(u, v)_D = \langle D u, v \rangle$ on a real inner product
space. -/
def weightedInner (D : H →L[ℝ] H) (u v : H) : ℝ :=
  ⟪D u, v⟫_ℝ

/-- Definitional expansion of `Papers.arxiv_2105_10432.weightedInner`. -/
theorem weightedInner_def (D : H →L[ℝ] H) (u v : H) :
    weightedInner D u v = ⟪D u, v⟫_ℝ :=
  rfl

/-- The $D$-weighted norm $\|u\|_D = \langle D u, u \rangle^{1/2}$ on a real inner product
space. For nonnegative self-adjoint `D`, this is a seminorm; for strictly positive `D`, it is a
norm. -/
noncomputable def weightedNorm (D : H →L[ℝ] H) (u : H) : ℝ :=
  Real.sqrt ⟪D u, u⟫_ℝ

/-- Definitional expansion of `Papers.arxiv_2105_10432.weightedNorm`. -/
theorem weightedNorm_def (D : H →L[ℝ] H) (u : H) :
    weightedNorm D u = Real.sqrt ⟪D u, u⟫_ℝ :=
  rfl

/-- The $D$-weighted norm is nonnegative. -/
theorem weightedNorm_nonneg (D : H →L[ℝ] H) (u : H) : 0 ≤ weightedNorm D u :=
  Real.sqrt_nonneg _

/-- For a nonnegative operator `D`, `weightedNorm D u ^ 2 = ⟪D u, u⟫_ℝ`. -/
@[simp, grind =]
theorem weightedNorm_sq {D : H →L[ℝ] H} (hD : 0 ≤ D) (u : H) :
    weightedNorm D u ^ 2 = ⟪D u, u⟫_ℝ :=
  Real.sq_sqrt ((nonneg_iff_isPositive.mp hD).re_inner_nonneg_left u)

/-- For the identity operator `D = 1`, `weightedNorm 1 u = ‖u‖`. -/
@[simp, grind =]
theorem weightedNorm_id (u : H) : weightedNorm (1 : H →L[ℝ] H) u = ‖u‖ := by
  rw [weightedNorm_def, one_apply_eq_self, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg u)]

/-- At zero, `weightedNorm D 0 = 0`. -/
@[simp, grind =]
theorem weightedNorm_zero (D : H →L[ℝ] H) : weightedNorm D 0 = 0 := by
  simp [weightedNorm_def]

/-- Positive homogeneity of `weightedNorm`. -/
@[simp, grind =]
theorem weightedNorm_smul (D : H →L[ℝ] H) (c : ℝ) (u : H) :
    weightedNorm D (c • u) = |c| * weightedNorm D u := by
  rw [weightedNorm_def, weightedNorm_def, map_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, show c * (c * ⟪D u, u⟫_ℝ) = c ^ 2 * ⟪D u, u⟫_ℝ by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Negation invariance of `weightedNorm`. -/
@[simp, grind =]
theorem weightedNorm_neg (D : H →L[ℝ] H) (u : H) : weightedNorm D (-u) = weightedNorm D u := by
  simpa using weightedNorm_smul D (-1) u

/-- Symmetry of the weighted inner product for a symmetric operator `D`. -/
theorem weightedInner_symm {D : H →L[ℝ] H} (hD : (D : H →ₗ[ℝ] H).IsSymmetric) (u v : H) :
    weightedInner D u v = weightedInner D v u := by
  rw [weightedInner_def, weightedInner_def, ← coe_coe, hD u v, real_inner_comm]

/-- Cauchy-Schwarz inequality for the $D$-weighted inner product of a nonnegative operator `D`. -/
theorem abs_weightedInner_le {D : H →L[ℝ] H} (hD : 0 ≤ D) (u v : H) :
    |weightedInner D u v| ≤ weightedNorm D u * weightedNorm D v := by
  have hpos := nonneg_iff_isPositive.mp hD
  have hquad (t : ℝ) :
      0 ≤ t ^ 2 * weightedNorm D u ^ 2 + 2 * t * weightedInner D u v + weightedNorm D v ^ 2 := by
    have h0 : 0 ≤ ⟪D (t • u + v), t • u + v⟫_ℝ := hpos.re_inner_nonneg_left (t • u + v)
    have hsym : ⟪D v, u⟫_ℝ = ⟪D u, v⟫_ℝ := by
      rw [← coe_coe, hpos.isSymmetric v u, real_inner_comm]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hsym] at h0
    rw [weightedNorm_sq hD, weightedNorm_sq hD, weightedInner_def]
    linarith
  have hdisc : weightedInner D u v ^ 2 ≤ weightedNorm D u ^ 2 * weightedNorm D v ^ 2 := by
    rcases eq_or_ne (weightedNorm D u) 0 with hu | hu
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * weightedInner D u v + weightedNorm D v ^ 2 := fun t ↦ by
        simpa [hu] using hquad t
      have h0 : weightedInner D u v = 0 := by
        by_contra hne
        have hbad := hlin (-(weightedNorm D v ^ 2 + 1) / (2 * weightedInner D u v))
        have hval : 2 * (-(weightedNorm D v ^ 2 + 1) / (2 * weightedInner D u v)) *
            weightedInner D u v + weightedNorm D v ^ 2 = -1 := by
          field_simp [hne]
          ring
        linarith
      simp [hu, h0]
    · have hu2 : 0 < weightedNorm D u ^ 2 :=
        sq_pos_of_pos (lt_of_le_of_ne (weightedNorm_nonneg D u) (Ne.symm hu))
      have hmin := hquad (-(weightedInner D u v / weightedNorm D u ^ 2))
      have hval : (-(weightedInner D u v / weightedNorm D u ^ 2)) ^ 2 * weightedNorm D u ^ 2 +
          2 * (-(weightedInner D u v / weightedNorm D u ^ 2)) * weightedInner D u v +
          weightedNorm D v ^ 2 =
          weightedNorm D v ^ 2 - weightedInner D u v ^ 2 / weightedNorm D u ^ 2 := by
        field_simp [hu2.ne']
        ring
      rw [hval, sub_nonneg, div_le_iff₀ hu2] at hmin
      linarith
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (weightedNorm_nonneg D u) (weightedNorm_nonneg D v)) ?_
  rw [sq_abs, mul_pow]
  exact hdisc

/-- Triangle inequality for the $D$-weighted norm of a nonnegative operator `D`. -/
theorem weightedNorm_add_le {D : H →L[ℝ] H} (hD : 0 ≤ D) (u v : H) :
    weightedNorm D (u + v) ≤ weightedNorm D u + weightedNorm D v := by
  have hpos := nonneg_iff_isPositive.mp hD
  have hsym : ⟪D v, u⟫_ℝ = ⟪D u, v⟫_ℝ := by
    rw [← coe_coe, hpos.isSymmetric v u, real_inner_comm]
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (add_nonneg (weightedNorm_nonneg D u) (weightedNorm_nonneg D v)) ?_
  rw [weightedNorm_sq hD, map_add, inner_add_left, inner_add_right, inner_add_right, hsym]
  have hcs := abs_weightedInner_le hD u v
  have hle : weightedInner D u v ≤ weightedNorm D u * weightedNorm D v :=
    (le_abs_self _).trans hcs
  rw [weightedInner_def] at hle
  nlinarith [weightedNorm_sq hD u, weightedNorm_sq hD v]

/-- Triangle inequality for the $D$-weighted difference norm of a nonnegative operator `D`. -/
theorem weightedNorm_sub_le {D : H →L[ℝ] H} (hD : 0 ≤ D) (u v : H) :
    weightedNorm D (u - v) ≤ weightedNorm D u + weightedNorm D v := by
  simpa only [sub_eq_add_neg, weightedNorm_neg] using weightedNorm_add_le hD u (-v)

/-- Monotonicity of `weightedNorm` under the Loewner order `D₁ ≤ D₂`. -/
theorem weightedNorm_le_of_le {D₁ D₂ : H →L[ℝ] H} (hle : D₁ ≤ D₂) (u : H) :
    weightedNorm D₁ u ≤ weightedNorm D₂ u := by
  refine Real.sqrt_le_sqrt ?_
  have hpos : (D₂ - D₁).IsPositive := le_def.mp hle
  have h0 : 0 ≤ ⟪(D₂ - D₁) u, u⟫_ℝ := by
    simpa only [RCLike.re_to_real] using hpos.re_inner_nonneg_left u
  rw [sub_apply, inner_sub_left, sub_nonneg] at h0
  exact h0

/-- Scaling bound `weightedNorm D u ≤ √c * ‖u‖` whenever `D ≤ c • 1` and `0 ≤ c`. -/
theorem weightedNorm_le_sqrt_mul_norm {D : H →L[ℝ] H} {c : ℝ} (hc : 0 ≤ c)
    (hle : D ≤ c • (1 : H →L[ℝ] H)) (u : H) :
    weightedNorm D u ≤ Real.sqrt c * ‖u‖ := by
  refine (weightedNorm_le_of_le hle u).trans ?_
  rw [weightedNorm_def, smul_apply, one_apply_eq_self, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg u)]

/-- Lower norm bound `√c * ‖u‖ ≤ weightedNorm D u` whenever `c • 1 ≤ D` and `0 ≤ c`. -/
theorem sqrt_mul_norm_le_weightedNorm {D : H →L[ℝ] H} {c : ℝ} (hc : 0 ≤ c)
    (hle : c • (1 : H →L[ℝ] H) ≤ D) (u : H) :
    Real.sqrt c * ‖u‖ ≤ weightedNorm D u := by
  refine le_trans ?_ (weightedNorm_le_of_le hle u)
  rw [weightedNorm_def, smul_apply, one_apply_eq_self, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg u)]

/-- For `c • 1 ≤ D` with `0 < c`, `weightedNorm D u > 0` for nonzero `u`. -/
theorem weightedNorm_pos_of_smul_one_le {D : H →L[ℝ] H} {c : ℝ} (hc : 0 < c)
    (hle : c • (1 : H →L[ℝ] H) ≤ D) {u : H} (hu : u ≠ 0) :
    0 < weightedNorm D u := by
  have h1 : 0 < Real.sqrt c * ‖u‖ := mul_pos (Real.sqrt_pos.mpr hc) (norm_pos_iff.mpr hu)
  exact h1.trans_le (sqrt_mul_norm_le_weightedNorm hc.le hle u)

end WeightedNorm

section FiniteSpectralAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Minimum eigenvalue $\lambda_1$ of a self-adjoint operator on a nontrivial finite-dimensional
real Hilbert space. -/
noncomputable def minEigenvalue (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) [Nontrivial H] : ℝ :=
  hA.isSymmetric.eigenvaluesAsc rfl ⟨0, Module.finrank_pos⟩

/-- Maximum eigenvalue $\lambda_K$ of a self-adjoint operator on a nontrivial finite-dimensional
real Hilbert space. -/
noncomputable def maxEigenvalue (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) [Nontrivial H] : ℝ :=
  hA.isSymmetric.eigenvaluesAsc rfl
    ⟨Module.finrank ℝ H - 1, Nat.sub_lt Module.finrank_pos zero_lt_one⟩

/-- Definitional unfolding of `Papers.arxiv_2105_10432.minEigenvalue`. -/
theorem minEigenvalue_def (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) [Nontrivial H] :
    minEigenvalue A hA = hA.isSymmetric.eigenvaluesAsc rfl ⟨0, Module.finrank_pos⟩ :=
  rfl

/-- Definitional unfolding of `Papers.arxiv_2105_10432.maxEigenvalue`. -/
theorem maxEigenvalue_def (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) [Nontrivial H] :
    maxEigenvalue A hA = hA.isSymmetric.eigenvaluesAsc rfl
      ⟨Module.finrank ℝ H - 1, Nat.sub_lt Module.finrank_pos zero_lt_one⟩ :=
  rfl

/-- Every ascending eigenvalue is bounded below by `minEigenvalue A hA`. -/
theorem minEigenvalue_le_eigenvaluesAsc (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) [Nontrivial H]
    (i : Fin (Module.finrank ℝ H)) :
    minEigenvalue A hA ≤ hA.isSymmetric.eigenvaluesAsc rfl i :=
  hA.isSymmetric.eigenvaluesAsc_monotone rfl (Nat.zero_le i.1)

/-- Every ascending eigenvalue is bounded above by `maxEigenvalue A hA`. -/
theorem eigenvaluesAsc_le_maxEigenvalue (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) [Nontrivial H]
    (i : Fin (Module.finrank ℝ H)) :
    hA.isSymmetric.eigenvaluesAsc rfl i ≤ maxEigenvalue A hA :=
  hA.isSymmetric.eigenvaluesAsc_monotone rfl (Nat.le_pred_of_lt i.isLt)

/-- `minEigenvalue A hA ≤ maxEigenvalue A hA`. -/
theorem minEigenvalue_le_maxEigenvalue (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) [Nontrivial H] :
    minEigenvalue A hA ≤ maxEigenvalue A hA :=
  minEigenvalue_le_eigenvaluesAsc A hA _

/-- Every decreasingly-sorted eigenvalue lies between `minEigenvalue` and `maxEigenvalue`. -/
theorem eigenvalues_mem_Icc_min_max (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) [Nontrivial H]
    (i : Fin (Module.finrank ℝ H)) :
    hA.isSymmetric.eigenvalues rfl i ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA) := by
  have hrev := hA.isSymmetric.eigenvaluesAsc_rev rfl i
  rw [← hrev]
  exact ⟨minEigenvalue_le_eigenvaluesAsc A hA i.rev, eigenvaluesAsc_le_maxEigenvalue A hA i.rev⟩

/-- Every real number `μ` that is an eigenvalue of `A.toLinearMap` belongs to `spectrum ℝ A`. -/
theorem mem_spectrum_of_hasEigenvalue {A : H →L[ℝ] H} {μ : ℝ}
    (hμ : Module.End.HasEigenvalue A.toLinearMap μ) : μ ∈ spectrum ℝ A := by
  obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hu
  have hker : (μ • (1 : H →L[ℝ] H) - A) v = 0 := by
    change μ • v - A.toLinearMap v = 0
    rw [hv, sub_self]
  exact hv0 ((isUnit_iff_bijective.mp hu).injective (hker.trans (map_zero _).symm))

/-- Every element of `spectrum ℝ A` is an eigenvalue in `hA.isSymmetric.eigenvalues rfl`. -/
theorem exists_eigenvalues_eq_of_mem_spectrum {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ A) :
    ∃ i : Fin (Module.finrank ℝ H), hA.isSymmetric.eigenvalues rfl i = μ := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
  have hnotbij : ¬ Function.Bijective (μ • (1 : H →L[ℝ] H) - A) := fun hbij ↦
    hμ (isUnit_iff_bijective.mpr hbij)
  have hnotinj : ¬ Function.Injective (μ • (1 : H →L[ℝ] H) - A) := by
    intro hinj
    exact hnotbij
      ⟨hinj, (LinearMap.injective_iff_surjective (f := (μ • (1 : H →L[ℝ] H) - A).toLinearMap)).mp
        hinj⟩
  have hker : ∃ v : H, v ≠ 0 ∧ (μ • (1 : H →L[ℝ] H) - A) v = 0 := by
    by_contra hnone
    push Not at hnone
    refine hnotinj ((injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_)
    by_contra hv0
    exact hnone v hv0 hv
  obtain ⟨v, hv0, hv⟩ := hker
  have heig : A.toLinearMap v = μ • v := by
    change μ • v - A.toLinearMap v = 0 at hv
    exact (sub_eq_zero.mp hv).symm
  exact hA.isSymmetric.exists_eigenvalues_eq rfl
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr heig, hv0⟩)

/-- Characterization of `spectrum ℝ A` as the range of `hA.isSymmetric.eigenvalues rfl`. -/
theorem mem_spectrum_iff_exists_eigenvalues {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (μ : ℝ) :
    μ ∈ spectrum ℝ A ↔ ∃ i : Fin (Module.finrank ℝ H), hA.isSymmetric.eigenvalues rfl i = μ :=
  ⟨exists_eigenvalues_eq_of_mem_spectrum hA, by
    rintro ⟨i, rfl⟩
    exact mem_spectrum_of_hasEigenvalue (hA.isSymmetric.hasEigenvalue_eigenvalues rfl i)⟩

/-- Characterization of `spectrum ℝ A` as the range of `hA.isSymmetric.eigenvaluesAsc rfl`. -/
theorem mem_spectrum_iff_exists_eigenvaluesAsc {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (μ : ℝ) :
    μ ∈ spectrum ℝ A ↔
      ∃ i : Fin (Module.finrank ℝ H), hA.isSymmetric.eigenvaluesAsc rfl i = μ := by
  rw [mem_spectrum_iff_exists_eigenvalues hA]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, by simpa [hA.isSymmetric.eigenvaluesAsc_rev] using hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨i.rev, by rw [← hA.isSymmetric.eigenvaluesAsc_rev rfl i.rev]; simpa using hi⟩⟩

/-- `minEigenvalue A hA` belongs to `spectrum ℝ A`. -/
theorem minEigenvalue_mem_spectrum (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) [Nontrivial H] :
    minEigenvalue A hA ∈ spectrum ℝ A :=
  (mem_spectrum_iff_exists_eigenvaluesAsc hA _).mpr ⟨_, rfl⟩

/-- `maxEigenvalue A hA` belongs to `spectrum ℝ A`. -/
theorem maxEigenvalue_mem_spectrum (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) [Nontrivial H] :
    maxEigenvalue A hA ∈ spectrum ℝ A :=
  (mem_spectrum_iff_exists_eigenvaluesAsc hA _).mpr ⟨_, rfl⟩

/-- Spectral enclosure: `spectrum ℝ A ⊆ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA)`. -/
theorem spectrum_subset_Icc_min_max (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) [Nontrivial H] :
    spectrum ℝ A ⊆ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA) := by
  intro μ hμ
  obtain ⟨i, rfl⟩ := (mem_spectrum_iff_exists_eigenvalues hA μ).mp hμ
  exact eigenvalues_mem_Icc_min_max A hA i

/-- Sharp Loewner lower bound `(minEigenvalue A hA) • 1 ≤ A`. -/
theorem minEigenvalue_smul_one_le (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) [Nontrivial H] :
    minEigenvalue A hA • (1 : H →L[ℝ] H) ≤ A :=
  (smul_one_le_iff_spectrum_subset_Ici hA).mpr fun _ hμ ↦
    (spectrum_subset_Icc_min_max A hA hμ).1

/-- Sharp Loewner upper bound `A ≤ (maxEigenvalue A hA) • 1`. -/
theorem le_maxEigenvalue_smul_one (A : H →L[ℝ] H) (hA : IsSelfAdjoint A) [Nontrivial H] :
    A ≤ maxEigenvalue A hA • (1 : H →L[ℝ] H) :=
  (le_smul_one_iff_spectrum_subset_Iic hA).mpr fun _ hμ ↦
    (spectrum_subset_Icc_min_max A hA hμ).2

/-- If `δ • 1 ≤ A`, then `δ ≤ minEigenvalue A hA`. -/
theorem le_minEigenvalue_of_smul_one_le {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) [Nontrivial H]
    {δ : ℝ} (hδA : δ • (1 : H →L[ℝ] H) ≤ A) : δ ≤ minEigenvalue A hA :=
  (smul_one_le_iff_spectrum_subset_Ici hA).mp hδA (minEigenvalue_mem_spectrum A hA)

/-- If `0 < minEigenvalue A hA`, then `A` is strictly positive. -/
theorem isStrictlyPositive_of_minEigenvalue_pos {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    [Nontrivial H] (hmin : 0 < minEigenvalue A hA) : IsStrictlyPositive A :=
  isStrictlyPositive_of_smul_one_le hA hmin (minEigenvalue_smul_one_le A hA)

/-- Rank-one spectral decomposition of `cfc f A` for any function `f : ℝ → ℝ`. -/
theorem cfc_eq_sum_rankOne {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (f : ℝ → ℝ) :
    cfc f A = ∑ i : Fin (Module.finrank ℝ H),
      f (hA.isSymmetric.eigenvalues rfl i) •
        InnerProductSpace.rankOne ℝ (hA.isSymmetric.eigenvectorBasis rfl i)
          (hA.isSymmetric.eigenvectorBasis rfl i) := by
  have hcomp := hA.isSymmetric.toContinuousLinearMap_cfc (𝕜 := ℝ) (E := H) f
  have hA_coe : LinearMap.toContinuousLinearMap A.toLinearMap = A := by ext x; rfl
  rw [hA_coe] at hcomp
  rw [← hcomp, hA.isSymmetric.cfc_eq_sum rfl f]
  ext x
  simp

/-- Spectral eigenbasis expansion of `cfc f A u`:
`cfc f A u = ∑ k, (f (λ_k) * ⟪ψ_k, u⟫) • ψ_k`. -/
theorem cfc_apply_eigenbasis {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (f : ℝ → ℝ) (u : H) :
    cfc f A u = ∑ i : Fin (Module.finrank ℝ H),
      (f (hA.isSymmetric.eigenvalues rfl i) *
        ⟪hA.isSymmetric.eigenvectorBasis rfl i, u⟫_ℝ) •
        hA.isSymmetric.eigenvectorBasis rfl i := by
  rw [cfc_eq_sum_rankOne hA f]
  simp only [sum_apply, smul_apply, rankOne_apply]
  exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _

/-- Ascending-order spectral expansion of `cfc f A u`. -/
theorem cfc_apply_eigenvaluesAsc {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (f : ℝ → ℝ) (u : H) :
    let b := (hA.isSymmetric.eigenvectorBasis rfl).reindex Fin.revPerm
    cfc f A u = ∑ i : Fin (Module.finrank ℝ H),
      (f (hA.isSymmetric.eigenvaluesAsc rfl i) * ⟪b i, u⟫_ℝ) • b i := by
  intro b
  rw [cfc_apply_eigenbasis hA f u]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  simp [b]

/-- Spectral mapping theorem for finite-dimensional self-adjoint operators:
`spectrum ℝ (cfc f A) = f '' spectrum ℝ A`. -/
theorem spectrum_cfc {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (f : ℝ → ℝ) :
    spectrum ℝ (cfc f A) = f '' spectrum ℝ A :=
  cfc_map_spectrum (R := ℝ) f A hA ((A.finite_spectrum ℝ).continuousOn _)

/-- Positivity characterization: `0 ≤ cfc f A` if and only if `0 ≤ f μ` on `spectrum ℝ A`. -/
theorem cfc_nonneg_iff_spectrum {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (f : ℝ → ℝ) :
    0 ≤ cfc f A ↔ ∀ μ ∈ spectrum ℝ A, 0 ≤ f μ :=
  cfc_nonneg_iff f A ((A.finite_spectrum ℝ).continuousOn _) hA

/-- Strict positivity characterization: `IsStrictlyPositive (cfc f A)` if and only if
`0 < f μ` on `spectrum ℝ A`. -/
theorem cfc_isStrictlyPositive_iff_spectrum {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (f : ℝ → ℝ) :
    IsStrictlyPositive (cfc f A) ↔ ∀ μ ∈ spectrum ℝ A, 0 < f μ :=
  cfc_isStrictlyPositive_iff f A ((A.finite_spectrum ℝ).continuousOn _) hA

/-- Lower Loewner bound `c • 1 ≤ cfc f A` if and only if `c ≤ f μ` on `spectrum ℝ A`. -/
theorem smul_one_le_cfc_iff_spectrum {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (f : ℝ → ℝ) (c : ℝ) :
    c • (1 : H →L[ℝ] H) ≤ cfc f A ↔ ∀ μ ∈ spectrum ℝ A, c ≤ f μ := by
  rw [smul_one_le_iff_spectrum_subset_Ici (cfc_predicate f A), spectrum_cfc hA f]
  constructor
  · intro h μ hμ
    exact h ⟨μ, hμ, rfl⟩
  · rintro h _ ⟨μ, hμ, rfl⟩
    exact h μ hμ

/-- Upper Loewner bound `cfc f A ≤ c • 1` if and only if `f μ ≤ c` on `spectrum ℝ A`. -/
theorem cfc_le_smul_one_iff_spectrum {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (f : ℝ → ℝ) (c : ℝ) :
    cfc f A ≤ c • (1 : H →L[ℝ] H) ↔ ∀ μ ∈ spectrum ℝ A, f μ ≤ c := by
  rw [le_smul_one_iff_spectrum_subset_Iic (cfc_predicate f A), spectrum_cfc hA f]
  constructor
  · intro h μ hμ
    exact h ⟨μ, hμ, rfl⟩
  · rintro h _ ⟨μ, hμ, rfl⟩
    exact h μ hμ

/-- Weighted quadratic-form identity for `cfc d A`:
`⟪cfc d A u, u⟫_ℝ = ∑ i, d (λ_i) * ⟪ψ_i, u⟫_ℝ ^ 2`. -/
theorem inner_cfc_self_eq_sum {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (d : ℝ → ℝ) (u : H) :
    ⟪cfc d A u, u⟫_ℝ = ∑ i : Fin (Module.finrank ℝ H),
      d (hA.isSymmetric.eigenvalues rfl i) *
        ⟪hA.isSymmetric.eigenvectorBasis rfl i, u⟫_ℝ ^ 2 := by
  rw [cfc_apply_eigenbasis hA d u, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, mul_assoc, sq]

/-- Weighted norm comparison for commuting spectral operators `D = cfc d A ≥ 0`:
if `|f μ| ≤ g μ` for all `μ ∈ spectrum ℝ A`, then
`weightedNorm (cfc d A) (cfc f A u) ≤ weightedNorm (cfc d A) (cfc g A u)`. -/
theorem weightedNorm_cfc_apply_le_weightedNorm_cfc {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {d f g : ℝ → ℝ} (hd : ∀ μ ∈ spectrum ℝ A, 0 ≤ d μ)
    (hfg : ∀ μ ∈ spectrum ℝ A, |f μ| ≤ g μ) (u : H) :
    weightedNorm (cfc d A) (cfc f A u) ≤ weightedNorm (cfc d A) (cfc g A u) := by
  have hcont_d : ContinuousOn d (spectrum ℝ A) := (A.finite_spectrum ℝ).continuousOn _
  have hcont_f : ContinuousOn f (spectrum ℝ A) := (A.finite_spectrum ℝ).continuousOn _
  have hcont_g : ContinuousOn g (spectrum ℝ A) := (A.finite_spectrum ℝ).continuousOn _
  have hmul_f : (cfc d A) (cfc f A u) = cfc (fun μ ↦ d μ * f μ) A u := by
    rw [← mul_apply_eq_comp, ← cfc_mul d f A hcont_d hcont_f]
  have hmul_g : (cfc d A) (cfc g A u) = cfc (fun μ ↦ d μ * g μ) A u := by
    rw [← mul_apply_eq_comp, ← cfc_mul d g A hcont_d hcont_g]
  have hf_sq : cfc (fun μ ↦ d μ * f μ ^ 2) A = cfc (fun μ ↦ f μ * (d μ * f μ)) A :=
    cfc_congr fun μ _ ↦ by ring
  have hcomp_f : ⟪cfc d A (cfc f A u), cfc f A u⟫_ℝ =
      ⟪cfc (fun μ ↦ d μ * f μ ^ 2) A u, u⟫_ℝ := by
    rw [hmul_f, ((cfc_predicate f A).isSymmetric.apply_clm _ u).symm,
      ← mul_apply_eq_comp, ← cfc_mul f (fun μ ↦ d μ * f μ) A hcont_f
      (hcont_d.mul hcont_f), hf_sq]
  have hg_sq : cfc (fun μ ↦ d μ * g μ ^ 2) A = cfc (fun μ ↦ g μ * (d μ * g μ)) A :=
    cfc_congr fun μ _ ↦ by ring
  have hcomp_g : ⟪cfc d A (cfc g A u), cfc g A u⟫_ℝ =
      ⟪cfc (fun μ ↦ d μ * g μ ^ 2) A u, u⟫_ℝ := by
    rw [hmul_g, ((cfc_predicate g A).isSymmetric.apply_clm _ u).symm,
      ← mul_apply_eq_comp, ← cfc_mul g (fun μ ↦ d μ * g μ) A hcont_g
      (hcont_d.mul hcont_g), hg_sq]
  rw [weightedNorm_def, weightedNorm_def, hcomp_f, hcomp_g, inner_cfc_self_eq_sum hA,
    inner_cfc_self_eq_sum hA]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  set μ := hA.isSymmetric.eigenvalues rfl i
  have hμ : μ ∈ spectrum ℝ A := (mem_spectrum_iff_exists_eigenvalues hA μ).mpr ⟨i, rfl⟩
  have hsq : f μ ^ 2 ≤ g μ ^ 2 := by
    rw [← sq_abs (f μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hfg μ hμ) 2
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq (hd μ hμ)) (sq_nonneg _)

/-- Operator-norm bound `weightedNorm (cfc d A) (cfc f A u) ≤ C * weightedNorm (cfc d A) u`
whenever `0 ≤ d` and `|f| ≤ C` on `spectrum ℝ A` with `0 ≤ C`. -/
theorem weightedNorm_cfc_apply_le {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {d f : ℝ → ℝ} (hd : ∀ μ ∈ spectrum ℝ A, 0 ≤ d μ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ μ ∈ spectrum ℝ A, |f μ| ≤ C) (u : H) :
    weightedNorm (cfc d A) (cfc f A u) ≤ C * weightedNorm (cfc d A) u := by
  have hle := weightedNorm_cfc_apply_le_weightedNorm_cfc hA hd (g := fun _ ↦ C) hf u
  have hc : cfc (fun _ : ℝ ↦ C) A u = C • u := by
    rw [cfc_const C A, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
  rwa [hc, weightedNorm_smul, abs_of_nonneg hC] at hle

/-- Pointwise norm bound `‖cfc f A u‖ ≤ C * ‖u‖` whenever `|f μ| ≤ C` for all `μ ∈ spectrum ℝ A`
and `0 ≤ C`. -/
theorem norm_cfc_apply_le {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ μ ∈ spectrum ℝ A, |f μ| ≤ C) (u : H) :
    ‖cfc f A u‖ ≤ C * ‖u‖ := by
  have hd : ∀ μ ∈ spectrum ℝ A, (0 : ℝ) ≤ 1 := fun _ _ ↦ zero_le_one
  have h := weightedNorm_cfc_apply_le hA hd hC hf u
  have h1 : cfc (fun _ : ℝ ↦ (1 : ℝ)) A = 1 := cfc_one ℝ A
  simpa [h1] using h

/-- Operator-norm bound `‖cfc f A‖ ≤ C` whenever `|f μ| ≤ C` on `spectrum ℝ A` and `0 ≤ C`. -/
theorem norm_cfc_le_of_spectrum {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ μ ∈ spectrum ℝ A, |f μ| ≤ C) :
    ‖cfc f A‖ ≤ C :=
  opNorm_le_bound _ hC (norm_cfc_apply_le hA hC hf)

/-- Commutation of Bochner set integrals with `cfc` for finite-dimensional self-adjoint operators
under scalar integrability on `spectrum ℝ A`. -/
theorem integrableOn_cfc_of_finite_spectrum {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {s : Set ℝ} {g : ℝ → ℝ → ℝ} (hg : ∀ μ ∈ spectrum ℝ A, IntegrableOn (fun t ↦ g t μ) s) :
    IntegrableOn (fun t ↦ cfc (g t) A) s := by
  simp_rw [cfc_eq_sum_rankOne hA]
  refine integrable_finsetSum _ fun i _ ↦ ?_
  have hμ : hA.isSymmetric.eigenvalues rfl i ∈ spectrum ℝ A :=
    (mem_spectrum_iff_exists_eigenvalues hA _).mpr ⟨i, rfl⟩
  exact (hg _ hμ).smul_const _

/-- Commutation of Bochner set integrals with `cfc`:
`∫ t in s, cfc (g t) A = cfc (fun μ ↦ ∫ t in s, g t μ) A`. -/
theorem cfc_setIntegral_of_integrableOn {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {s : Set ℝ} {g : ℝ → ℝ → ℝ} (hg : ∀ μ ∈ spectrum ℝ A, IntegrableOn (fun t ↦ g t μ) s) :
    ∫ t in s, cfc (g t) A = cfc (fun μ ↦ ∫ t in s, g t μ) A := by
  simp_rw [cfc_eq_sum_rankOne hA]
  rw [integral_finsetSum _ fun i _ ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact integral_smul_const _ _
  · have hμ : hA.isSymmetric.eigenvalues rfl i ∈ spectrum ℝ A :=
      (mem_spectrum_iff_exists_eigenvalues hA _).mpr ⟨i, rfl⟩
    exact (hg _ hμ).smul_const _

/-- Commutation of interval integrals with `cfc` for finite-dimensional self-adjoint operators. -/
theorem intervalIntegrable_cfc_of_intervalIntegrable {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {a b : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ∀ μ ∈ spectrum ℝ A, IntervalIntegrable (fun t ↦ g t μ) volume a b) :
    IntervalIntegrable (fun t ↦ cfc (g t) A) volume a b := by
  simp_rw [cfc_eq_sum_rankOne hA]
  refine ⟨integrable_finsetSum _ fun i _ ↦ ?_, integrable_finsetSum _ fun i _ ↦ ?_⟩
  · have hμ : hA.isSymmetric.eigenvalues rfl i ∈ spectrum ℝ A :=
      (mem_spectrum_iff_exists_eigenvalues hA _).mpr ⟨i, rfl⟩
    exact (hg _ hμ).1.smul_const _
  · have hμ : hA.isSymmetric.eigenvalues rfl i ∈ spectrum ℝ A :=
      (mem_spectrum_iff_exists_eigenvalues hA _).mpr ⟨i, rfl⟩
    exact (hg _ hμ).2.smul_const _

/-- Commutation of interval integrals with `cfc`:
`∫ t in a..b, cfc (g t) A = cfc (fun μ ↦ ∫ t in a..b, g t μ) A`. -/
theorem cfc_intervalIntegral_of_intervalIntegrable {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {a b : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ∀ μ ∈ spectrum ℝ A, IntervalIntegrable (fun t ↦ g t μ) volume a b) :
    ∫ t in a..b, cfc (g t) A = cfc (fun μ ↦ ∫ t in a..b, g t μ) A := by
  simp_rw [cfc_eq_sum_rankOne hA]
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ) fun i _ ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact intervalIntegral.integral_smul_const _ _
  · have hμ : hA.isSymmetric.eigenvalues rfl i ∈ spectrum ℝ A :=
      (mem_spectrum_iff_exists_eigenvalues hA _).mpr ⟨i, rfl⟩
    exact ⟨(hg _ hμ).1.smul_const _, (hg _ hμ).2.smul_const _⟩

/-- Differentiation of `t ↦ cfc (g t) A` from pointwise differentiation on `spectrum ℝ A`. -/
theorem hasDerivAt_cfc {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {g g' : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (hg : ∀ μ ∈ spectrum ℝ A, HasDerivAt (fun t ↦ g t μ) (g' t₀ μ) t₀) :
    HasDerivAt (fun t ↦ cfc (g t) A) (cfc (g' t₀) A) t₀ := by
  simp_rw [cfc_eq_sum_rankOne hA]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have hμ : hA.isSymmetric.eigenvalues rfl i ∈ spectrum ℝ A :=
    (mem_spectrum_iff_exists_eigenvalues hA _).mpr ⟨i, rfl⟩
  exact (hg _ hμ).smul_const _

/-- Within-set differentiation of `t ↦ cfc (g t) A` from pointwise differentiation on
`spectrum ℝ A`. -/
theorem hasDerivWithinAt_cfc {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {g g' : ℝ → ℝ → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hg : ∀ μ ∈ spectrum ℝ A, HasDerivWithinAt (fun t ↦ g t μ) (g' t₀ μ) s t₀) :
    HasDerivWithinAt (fun t ↦ cfc (g t) A) (cfc (g' t₀) A) s t₀ := by
  simp_rw [cfc_eq_sum_rankOne hA]
  refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
  have hμ : hA.isSymmetric.eigenvalues rfl i ∈ spectrum ℝ A :=
    (mem_spectrum_iff_exists_eigenvalues hA _).mpr ⟨i, rfl⟩
  exact (hg _ hμ).smul_const _

/-- Filter limit of `t ↦ cfc (g t) A` from pointwise limits on `spectrum ℝ A`. -/
theorem tendsto_cfc {α : Type*} {l : Filter α} {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {g : α → ℝ → ℝ} {g₀ : ℝ → ℝ}
    (hg : ∀ μ ∈ spectrum ℝ A, Tendsto (fun t ↦ g t μ) l (𝓝 (g₀ μ))) :
    Tendsto (fun t ↦ cfc (g t) A) l (𝓝 (cfc g₀ A)) := by
  simp_rw [cfc_eq_sum_rankOne hA]
  refine tendsto_finsetSum _ fun i _ ↦ ?_
  have hμ : hA.isSymmetric.eigenvalues rfl i ∈ spectrum ℝ A :=
    (mem_spectrum_iff_exists_eigenvalues hA _).mpr ⟨i, rfl⟩
  exact (hg _ hμ).smul_const _

/-- Agreement of spectral exponential `cfc (fun μ ↦ Real.exp (g μ)) A` with
`NormedSpace.exp (cfc g A)`. -/
theorem cfc_exp_eq_normedSpace_exp {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (g : ℝ → ℝ) :
    cfc (fun μ ↦ Real.exp (g μ)) A = NormedSpace.exp (cfc g A) := by
  rw [← CFC.real_exp_eq_normedSpace_exp (cfc_predicate g A),
    ← cfc_comp' Real.exp g A (by fun_prop) ((A.finite_spectrum ℝ).continuousOn _) hA]

/-- Specialization of `cfc_exp_eq_normedSpace_exp` to `t • A`:
`NormedSpace.exp (t • A) = cfc (fun μ ↦ Real.exp (t * μ)) A`. -/
theorem exp_smul_eq_cfc {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (t : ℝ) :
    NormedSpace.exp (t • A) = cfc (fun μ ↦ Real.exp (t * μ)) A := by
  have hsmul : t • A = cfc (fun μ ↦ t * μ) A := by
    conv_lhs => rw [← cfc_id ℝ A]
    rw [← cfc_const_mul t (id : ℝ → ℝ) A (by fun_prop)]
    rfl
  rw [hsmul, ← cfc_exp_eq_normedSpace_exp hA (fun μ ↦ t * μ)]

/-- Spectral inversion: if `g μ ≠ 0` for all `μ ∈ spectrum ℝ A`, then `cfc g A` is a unit with
inverse `cfc (fun μ ↦ (g μ)⁻¹) A`. -/
theorem cfc_mul_inv_eq_one {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {g : ℝ → ℝ}
    (hg : ∀ μ ∈ spectrum ℝ A, g μ ≠ 0) :
    cfc g A * cfc (fun μ ↦ (g μ)⁻¹) A = 1 := by
  have hcont_g : ContinuousOn g (spectrum ℝ A) := (A.finite_spectrum ℝ).continuousOn _
  have hcont_inv : ContinuousOn (fun μ ↦ (g μ)⁻¹) (spectrum ℝ A) :=
    (A.finite_spectrum ℝ).continuousOn _
  rw [← cfc_mul g (fun μ ↦ (g μ)⁻¹) A hcont_g hcont_inv, ← cfc_one ℝ A]
  exact cfc_congr fun μ hμ ↦ mul_inv_cancel₀ (hg μ hμ)

/-- Spectral inversion commutativity: `cfc (fun μ ↦ (g μ)⁻¹) A * cfc g A = 1`. -/
theorem cfc_inv_mul_eq_one {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {g : ℝ → ℝ}
    (hg : ∀ μ ∈ spectrum ℝ A, g μ ≠ 0) :
    cfc (fun μ ↦ (g μ)⁻¹) A * cfc g A = 1 := by
  have hcont_g : ContinuousOn g (spectrum ℝ A) := (A.finite_spectrum ℝ).continuousOn _
  have hcont_inv : ContinuousOn (fun μ ↦ (g μ)⁻¹) (spectrum ℝ A) :=
    (A.finite_spectrum ℝ).continuousOn _
  rw [← cfc_mul (fun μ ↦ (g μ)⁻¹) g A hcont_inv hcont_g, ← cfc_one ℝ A]
  exact cfc_congr fun μ hμ ↦ inv_mul_cancel₀ (hg μ hμ)

/-- Equivalence for solving linear operator equations `cfc g A w = φ` when `g` is nonzero on
`spectrum ℝ A`. -/
theorem cfc_apply_eq_iff {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {g : ℝ → ℝ}
    (hg : ∀ μ ∈ spectrum ℝ A, g μ ≠ 0) (w φ : H) :
    cfc g A w = φ ↔ w = cfc (fun μ ↦ (g μ)⁻¹) A φ := by
  constructor
  · intro h
    calc
      w = (1 : H →L[ℝ] H) w := rfl
      _ = (cfc (fun μ ↦ (g μ)⁻¹) A * cfc g A) w := by rw [cfc_inv_mul_eq_one hA hg]
      _ = cfc (fun μ ↦ (g μ)⁻¹) A (cfc g A w) := by rw [mul_apply_eq_comp]
      _ = cfc (fun μ ↦ (g μ)⁻¹) A φ := by rw [h]
  · intro h
    calc
      cfc g A w = cfc g A (cfc (fun μ ↦ (g μ)⁻¹) A φ) := by rw [h]
      _ = (cfc g A * cfc (fun μ ↦ (g μ)⁻¹) A) φ := by rw [mul_apply_eq_comp]
      _ = (1 : H →L[ℝ] H) φ := by rw [cfc_mul_inv_eq_one hA hg]
      _ = φ := rfl

/-- Ring inverse of `cfc g A` when `g` never vanishes on `spectrum ℝ A`. -/
theorem ringInverse_cfc_eq {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {g : ℝ → ℝ}
    (hg : ∀ μ ∈ spectrum ℝ A, g μ ≠ 0) :
    Ring.inverse (cfc g A) = cfc (fun μ ↦ (g μ)⁻¹) A := by
  let u : (H →L[ℝ] H)ˣ :=
    ⟨cfc g A, cfc (fun μ ↦ (g μ)⁻¹) A, cfc_mul_inv_eq_one hA hg, cfc_inv_mul_eq_one hA hg⟩
  simpa [u] using Ring.inverse_unit u

end FiniteSpectralAPI

end Papers.arxiv_2105_10432
